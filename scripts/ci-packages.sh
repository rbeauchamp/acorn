#!/bin/bash
# Immutable, write-isolated, Sigstore-attested GHCR CI package helper for Acorn.
#
# Read-only / restore commands (zero network writes, zero write credentials):
#   compute-dirty-cone <base_sha>
#   compute-provenance-exclusions
#   warm-single-stage-max-excluded
#   main-base-max-ancestors
#   mathlib-cone-key [commit_ref]
#   materialize-deps
#   restore-mathlib-cone
#   restore-tool-builds
#   restore-ci-deps [--role <all|build|checks|regula|no-comments>]
#   restore-main-base [base_ref]
#   restore-verify-shards <output_bin>
#   provision-no-comments
#   pack-phase1-build <output_tar_zst> <expected_commit_sha>
#   unpack-phase1-build <input_tar_zst> <expected_sha256>
#   pack-phase1-tools <output_tar_zst> <expected_commit_sha>
#   unpack-phase1-tools <input_tar_zst> <expected_sha256>
#   pack-phase1-dep-libs <output_tar_zst> <expected_commit_sha>
#   unpack-phase1-dep-libs <input_tar_zst> <expected_sha256>
#   write-regula-shard-meta <out_meta> <receipt> <sha> <run_id> <s> <K> <dur_s> <verdict_line> <prov_s>
#   verify-regula-shards <verify_shards_bin> <profile> <K> <sha> <run_id> <receipt_dir> [--summary-out <file>]
#   write-local-regula-receipt <out_json> <sha> <run_id> <log_file>
#   verify-local-regula-receipt <sha> <run_id> <receipt_json>
#   write-no-comments-receipt <out_json> <sha> <base_ref> <merge_base> <run_id> <s> <K> <nc_ver> <dur_s> <stdout_file> <prov_s>
#   verify-no-comments-shards <K> <sha> <merge_base> <nc_ver> <run_id> <receipt_dir> [--summary-out <file>]
#   download-run-artifact --repo <owner/repo> --run-id <run_id> --dest <dir> --attempt-timeout <sec> [--attempts <1..5>] --name <artifact> [--name <artifact> ...]
#   check-tag <package_name> <tag>
#   verify-tag <package_name> <tag> [expected_rev]
#
# Publish commands (used only by .github/workflows/publish-ci-packages.yml on main):
#   pack-mathlib-cone <output_tar_zst>
#   pack-main-base <output_tar_zst>
#   push-oci <package_name> <tag> <tar_zst_file> <revision_sha>
set -euo pipefail

usage() {
  cat >&2 <<'EOF'
usage: ./scripts/ci-packages.sh <command> [args...]
  compute-dirty-cone <base_sha>
  compute-provenance-exclusions
  warm-single-stage-max-excluded
  main-base-max-ancestors
  mathlib-cone-key [commit_ref]
  materialize-deps
  restore-mathlib-cone
  restore-tool-builds
  restore-ci-deps [--role <all|build|checks|regula|no-comments>]
  restore-main-base [base_ref]
  restore-verify-shards <output_bin>
  provision-no-comments
  pack-phase1-build <output_tar_zst> <expected_commit_sha>
  unpack-phase1-build <input_tar_zst> <expected_sha256>
  pack-phase1-tools <output_tar_zst> <expected_commit_sha>
  unpack-phase1-tools <input_tar_zst> <expected_sha256>
  pack-phase1-dep-libs <output_tar_zst> <expected_commit_sha>
  unpack-phase1-dep-libs <input_tar_zst> <expected_sha256>
  write-regula-shard-meta <out_meta> <receipt> <sha> <run_id> <s> <K> <dur_s> <verdict_line> <prov_s>
  verify-regula-shards <verify_shards_bin> <profile> <K> <sha> <run_id> <receipt_dir> [--summary-out <file>]
  write-local-regula-receipt <out_json> <sha> <run_id> <log_file>
  verify-local-regula-receipt <sha> <run_id> <receipt_json>
  write-no-comments-receipt <out_json> <sha> <base_ref> <merge_base> <run_id> <s> <K> <nc_ver> <dur_s> <stdout_file> <prov_s>
  verify-no-comments-shards <K> <sha> <merge_base> <nc_ver> <run_id> <receipt_dir> [--summary-out <file>]
  download-run-artifact --repo <owner/repo> --run-id <run_id> --dest <dir> --attempt-timeout <sec> [--attempts <1..5>] --name <artifact> [--name <artifact> ...]
  check-tag <acorn-mathlib-cone|acorn-main-base> <tag>
  verify-tag <acorn-mathlib-cone|acorn-main-base> <tag> [expected_rev]
  pack-mathlib-cone <output_tar_zst>
  pack-main-base <output_tar_zst>
  push-oci <acorn-mathlib-cone|acorn-main-base> <tag> <tar_zst_file> <revision_sha>
EOF
}

GHCR_OWNER='rbeauchamp'
GHCR_SOURCE_REPO='rbeauchamp/acorn'
GHCR_SOURCE_REPO_ID='1372057512'
GHCR_SOURCE_OWNER_ID='471149'
SIGNER_WORKFLOW='rbeauchamp/acorn/.github/workflows/publish-ci-packages.yml'
SIGNER_REF='refs/heads/main'
PKG_MATHLIB_CONE='acorn-mathlib-cone'
PKG_MAIN_BASE='acorn-main-base'
PKG_REGULA_BUILD='regula-build'
PKG_LEAN_INTENT_BUILD='lean-intent-build'
REGULA_SOURCE_REPO='rbeauchamp/regula'
LEAN_INTENT_SOURCE_REPO='rbeauchamp/lean-intent'
PIN_FILE='lean/ci-packages.pin'
CONE_STAMP_FILE='lean/.lake/packages/.acorn-mathlib-cone.stamp'

EMPTY_CONFIG_JSON='{}'
EMPTY_CONFIG_DIGEST='sha256:44136fa355b3678a1146ad16f7e8649e94fb4fc21fe77e8310c060f61caaff8a'
EMPTY_CONFIG_MEDIA_TYPE='application/vnd.oci.empty.v1+json'
OCI_MANIFEST_MEDIA_TYPE='application/vnd.oci.image.manifest.v1+json'
OCI_INDEX_MEDIA_TYPE='application/vnd.oci.image.index.v1+json'
SIGSTORE_BUNDLE_MEDIA_TYPE='application/vnd.dev.sigstore.bundle.v0.3+json'
SLSA_PROVENANCE_PREDICATE_TYPE='https://slsa.dev/provenance/v1'
MAX_SIGSTORE_REFERRERS=8
MAX_SIGSTORE_BUNDLE_BYTES=1048576
ARTIFACT_MEDIA_TYPE='application/vnd.rbeauchamp.acorn.ci-package.v1'
LAYER_MEDIA_TYPE='application/vnd.rbeauchamp.acorn.ci-package.layer.v1.tar+zstd'
MONOLITHIC_MAX_BYTES=2147483648
LARGE_ARTIFACT_MIN_BYTES=10485760
SMALL_ARTIFACT_SPEED_LIMIT_BPS=1024
LARGE_ARTIFACT_SPEED_LIMIT_BPS=262144
CHUNK_BYTES=67108864
CHUNK_MIB=64
WARM_SINGLE_STAGE_MAX_EXCLUDED_MODULES=60
MAIN_BASE_MAX_ANCESTORS=5

MATHLIB_EXTRA_PKGS=(batteries aesop Qq plausible proofwidgets importGraph LeanSearchClient Cli)
LOCAL_WORKSPACE_PACKAGES=(acorn-contracts-exec acorn-contracts-verif acorn-worlds acorn-primitives acorn-agent-v2)

list_present_local_packages() {
  local entry entry_name allowed found pkg
  if [[ -L 'packages' ]]; then
    echo 'ci-packages: refusing symlinked packages/ root' >&2
    return 1
  fi
  if [[ -e 'packages' ]]; then
    [[ -d 'packages' ]] || {
      echo 'ci-packages: packages/ is not a real directory' >&2
      return 1
    }
    check_workspace_dir_containment 'packages' require-present || return 1
    while IFS= read -r -d '' entry; do
      entry_name="${entry##*/}"
      found=0
      for allowed in "${LOCAL_WORKSPACE_PACKAGES[@]}"; do
        if [[ "$entry_name" == "$allowed" ]]; then
          found=1
          break
        fi
      done
      if (( found == 0 )); then
        echo "ci-packages: unadmitted entry under packages/: $entry_name" >&2
        return 1
      fi
    done < <(
      shopt -s nullglob dotglob
      for entry in packages/*; do
        printf '%s\0' "$entry"
      done
    )
    for pkg in "${LOCAL_WORKSPACE_PACKAGES[@]}"; do
      if [[ -e "packages/$pkg" || -L "packages/$pkg" ]]; then
        check_workspace_dir_containment "packages/$pkg" require-present || return 1
        if [[ -e "packages/$pkg/.git" || -L "packages/$pkg/.git" ]]; then
          echo "ci-packages: local workspace package must not contain nested .git: packages/$pkg" >&2
          return 1
        fi
        printf '%s\n' "$pkg"
      fi
    done
  fi
}

caller_pwd=$(pwd -P) || {
  echo 'ci-packages: failed to resolve caller directory' >&2
  exit 1
}
cd "$(dirname "$0")/.."
repo_root=$(pwd -P) || {
  echo 'ci-packages: failed to resolve repository root' >&2
  exit 1
}

resolve_caller_path() {
  local raw="$1"
  if [[ "$raw" == /* ]]; then
    printf '%s\n' "$raw"
  else
    printf '%s/%s\n' "$caller_pwd" "$raw"
  fi
}

scratch_dir=''
extra_cleanup_dir=''
# Invoked by the EXIT/INT/TERM traps; ShellCheck does not trace trap callbacks.
# shellcheck disable=SC2317,SC2329
cleanup() {
  if [[ -n "$extra_cleanup_dir" && -d "$extra_cleanup_dir" ]]; then
    rm -rf -- "$extra_cleanup_dir"
    extra_cleanup_dir=''
  fi
  if [[ -n "$scratch_dir" && -d "$scratch_dir" ]]; then
    rm -rf -- "$scratch_dir"
    scratch_dir=''
  fi
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

ensure_scratch() {
  if [[ -z "$scratch_dir" ]]; then
    scratch_dir=$(mktemp -d)
    chmod 700 "$scratch_dir"
    scratch_dir=$(cd "$scratch_dir" && pwd -P)
  fi
}

require_tools() {
  local tool
  for tool in "$@"; do
    if ! command -v "$tool" >/dev/null 2>&1; then
      echo "ci-packages: required tool unavailable: $tool" >&2
      return 1
    fi
  done
}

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

sha256_file() {
  local file="$1"
  [[ -f "$file" && ! -L "$file" ]] || return 1
  openssl dgst -sha256 -r "$file" | awk '{print $1}'
}

sha256_stdin() {
  openssl dgst -sha256 -r | awk '{print $1}'
}

file_size_bytes() {
  local file="$1"
  [[ -f "$file" && ! -L "$file" ]] || return 1
  wc -c < "$file" | awk '{print $1}'
}

file_mtime_epoch() {
  local file="$1" epoch=''
  if epoch=$(stat -c %Y "$file" 2>/dev/null) && [[ "$epoch" =~ ^[0-9]+$ ]]; then
    printf '%s\n' "$epoch"
    return 0
  fi
  if epoch=$(stat -f %m "$file" 2>/dev/null) && [[ "$epoch" =~ ^[0-9]+$ ]]; then
    printf '%s\n' "$epoch"
    return 0
  fi
  return 1
}

format_utc_touch_stamp() {
  local epoch="$1" stamp=''
  if stamp=$(date -u -d "@$epoch" +%Y%m%d%H%M.%S 2>/dev/null) && [[ "$stamp" =~ ^[0-9]{12}\.[0-9]{2}$ ]]; then
    printf '%s\n' "$stamp"
    return 0
  fi
  if stamp=$(date -u -r "$epoch" +%Y%m%d%H%M.%S 2>/dev/null) && [[ "$stamp" =~ ^[0-9]{12}\.[0-9]{2}$ ]]; then
    printf '%s\n' "$stamp"
    return 0
  fi
  return 1
}

validate_package_name() {
  case "$1" in
    "$PKG_MATHLIB_CONE"|"$PKG_MAIN_BASE") return 0 ;;
    *)
      echo "ci-packages: unsupported package name: $1" >&2
      return 1 ;;
  esac
}

validate_pull_package_name() {
  case "$1" in
    "$PKG_MATHLIB_CONE"|"$PKG_MAIN_BASE"|"$PKG_REGULA_BUILD"|"$PKG_LEAN_INTENT_BUILD") return 0 ;;
    *)
      echo "ci-packages: unsupported pull package name: $1" >&2
      return 1 ;;
  esac
}

package_license_spdx() {
  case "$1" in
    "$PKG_MATHLIB_CONE") printf '%s\n' 'Apache-2.0 AND MIT' ;;
    "$PKG_MAIN_BASE") printf '%s\n' 'MIT' ;;
    *)
      echo "ci-packages: unsupported package name for license SPDX: $1" >&2
      return 1 ;;
  esac
}

validate_package_tag() {
  local pkg="$1" tag="$2"
  validate_package_name "$pkg" || return 1
  case "$pkg" in
    "$PKG_MATHLIB_CONE")
      if [[ ! "$tag" =~ ^cone-[0-9a-f]{64}$ ]]; then
        echo "ci-packages: invalid tag for ${pkg} (expected cone-<64hex>): $tag" >&2
        return 1
      fi ;;
    "$PKG_MAIN_BASE")
      if [[ ! "$tag" =~ ^sha-[0-9a-f]{40}$ ]]; then
        echo "ci-packages: invalid tag for ${pkg} (expected sha-<40hex>): $tag" >&2
        return 1
      fi ;;
  esac
}

check_workspace_dir_containment() {
  local rel_dir="$1" mode="${2:-require-present}" cur='' part real_dir
  local -a parts
  IFS='/' read -r -a parts <<< "$rel_dir"
  for part in "${parts[@]}"; do
    [[ -n "$part" && "$part" != '.' && "$part" != '..' ]] || {
      echo "ci-packages: invalid workspace directory path: $rel_dir" >&2
      return 1
    }
    cur="${cur:+$cur/}$part"
    if [[ -L "$cur" ]]; then
      echo "ci-packages: refusing symlinked workspace directory: $cur" >&2
      return 1
    elif [[ -e "$cur" && ! -d "$cur" ]]; then
      echo "ci-packages: refusing non-directory workspace path: $cur" >&2
      return 1
    elif [[ -d "$cur" ]]; then
      real_dir=$(cd "$cur" && pwd -P) || return 1
      if [[ "$real_dir" != "$repo_root/$cur" ]]; then
        echo "ci-packages: workspace directory resolves outside repo: $cur" >&2
        return 1
      fi
    elif [[ "$mode" != 'allow-missing' ]]; then
      echo "ci-packages: missing workspace directory: $cur" >&2
      return 1
    fi
  done
}

ensure_workspace_dir() {
  local rel_dir="$1" cur='' part real_dir
  local -a parts
  check_workspace_dir_containment "$rel_dir" allow-missing || return 1
  IFS='/' read -r -a parts <<< "$rel_dir"
  for part in "${parts[@]}"; do
    cur="${cur:+$cur/}$part"
    if [[ ! -e "$cur" ]]; then
      mkdir "$cur" 2>/dev/null || [[ -d "$cur" && ! -L "$cur" ]] || {
        echo "ci-packages: failed to create workspace directory: $cur" >&2
        return 1
      }
    fi
    if [[ -L "$cur" || ! -d "$cur" ]]; then
      echo "ci-packages: refusing non-directory or symlinked path: $cur" >&2
      return 1
    fi
    real_dir=$(cd "$cur" && pwd -P) || return 1
    if [[ "$real_dir" != "$repo_root/$cur" ]]; then
      echo "ci-packages: workspace directory resolves outside repo: $cur" >&2
      return 1
    fi
  done
  check_workspace_dir_containment "$rel_dir" require-present
}

# Portable POSIX awk Lean v4.37.1 module header import extractor.
# Input file lines: "<module_name>\t<filesystem_path>"
# Output file lines: "<module_name>\t<imported_module_name>"
# Exits non-zero on any malformed header (unterminated block comment, truncated
# import clause, or invalid module token) so callers fail closed.
extract_lean_imports() {
  local mod_file_list="$1" out_edges="$2"
  awk -v list_path="$mod_file_list" '
    BEGIN {
      FS = "\t"
      bom = sprintf("%c%c%c", 239, 187, 191)
      while ((rc = (getline entry < list_path)) > 0) {
        tab = index(entry, "\t")
        if (tab <= 1) {
          print "ci-packages: malformed module list entry" > "/dev/stderr"
          exit 2
        }
        mod = substr(entry, 1, tab - 1)
        path = substr(entry, tab + 1)
        state = "START"
        depth = 0
        done = 0
        lineno = 0
        while ((lrc = (getline line < path)) > 0) {
          lineno++
          if (lineno == 1 && substr(line, 1, 3) == bom) {
            line = substr(line, 4)
          }
          sub(/\r$/, "", line)
          clean = ""
          len = length(line)
          i = 1
          while (i <= len) {
            two = (i < len) ? substr(line, i, 2) : ""
            if (depth > 0) {
              if (two == "/-") {
                depth++
                i += 2
              } else if (two == "-/") {
                depth--
                i += 2
                if (depth == 0) {
                  clean = clean " "
                }
              } else {
                i++
              }
            } else {
              if (two == "--") {
                break
              } else if (two == "/-") {
                depth = 1
                i += 2
                clean = clean " "
              } else {
                clean = clean substr(line, i, 1)
                i++
              }
            }
          }
          n = split(clean, toks, /[ \t]+/)
          for (k = 1; k <= n; k++) {
            tok = toks[k]
            if (tok == "") continue
            if (state == "START") {
              if (tok == "module" || tok == "prelude") {
                continue
              } else if (tok == "public" || tok == "private" || tok == "meta") {
                state = "MODS"
              } else if (tok == "import") {
                state = "EXPECT_IMP"
              } else {
                done = 1
                break
              }
            } else if (state == "MODS") {
              if (tok == "public" || tok == "private" || tok == "meta") {
                continue
              } else if (tok == "import") {
                state = "EXPECT_IMP"
              } else {
                done = 1
                break
              }
            } else if (state == "EXPECT_IMP") {
              if (tok == "all") {
                state = "EXPECT_MOD"
              } else {
                gsub(/«|»/, "", tok)
                if (tok !~ /^[A-Za-z0-9_.\047-]+$/) {
                  print "ci-packages: unexpected import token in " path ": " tok > "/dev/stderr"
                  close(path)
                  exit 2
                }
                print mod "\t" tok
                state = "START"
              }
            } else if (state == "EXPECT_MOD") {
              gsub(/«|»/, "", tok)
              if (tok !~ /^[A-Za-z0-9_.\047-]+$/) {
                print "ci-packages: unexpected import-all token in " path ": " tok > "/dev/stderr"
                close(path)
                exit 2
              }
              print mod "\t" tok
              state = "START"
            }
          }
          if (done) break
        }
        close(path)
        if (lrc < 0) {
          print "ci-packages: failed to read Lean file: " path > "/dev/stderr"
          exit 2
        }
        if (depth != 0 || state == "EXPECT_IMP" || state == "EXPECT_MOD") {
          print "ci-packages: malformed Lean header in " path > "/dev/stderr"
          exit 2
        }
      }
      close(list_path)
      if (rc < 0) {
        print "ci-packages: failed to read module list: " list_path > "/dev/stderr"
        exit 2
      }
    }
  ' > "$out_edges"
}

# Portable POSIX awk BFS over tab-separated edges ("<src>\t<dst>").
# direction: "forward" follows src -> dst; "reverse" follows dst -> src.
bfs_closure() {
  local edges_file="$1" seeds_file="$2" direction="$3" out_file="$4"
  awk -v edges_path="$edges_file" -v seeds_path="$seeds_file" -v dir="$direction" '
    BEGIN {
      FS = "\t"
      while ((getline line < edges_path) > 0) {
        tab = index(line, "\t")
        if (tab <= 1) continue
        src = substr(line, 1, tab - 1)
        dst = substr(line, tab + 1)
        if (dir == "reverse") {
          u = dst; v = src
        } else {
          u = src; v = dst
        }
        deg[u]++
        adj[u, deg[u]] = v
      }
      close(edges_path)

      head = 1
      tail = 0
      while ((getline seed < seeds_path) > 0) {
        if (seed == "" || (seed in seen)) continue
        seen[seed] = 1
        tail++
        q[tail] = seed
      }
      close(seeds_path)

      while (head <= tail) {
        cur = q[head]
        head++
        d = deg[cur] + 0
        for (i = 1; i <= d; i++) {
          nxt = adj[cur, i]
          if (!(nxt in seen)) {
            seen[nxt] = 1
            tail++
            q[tail] = nxt
          }
        }
      }

      for (m in seen) {
        print m
      }
    }
  ' | LC_ALL=C sort -u > "$out_file"
}

# Build "<module_name>\t<fs_path>" for all tracked Lean source modules under lean/
# (excluding lean/lakefile.lean and lean/Bootstrap.lean) and present local packages/.
build_acorn_module_list() {
  local out_list="$1" ls_file path rel mod pkg pkg_pfx
  local -a local_pkgs=()
  ensure_scratch
  ls_file="$scratch_dir/acorn.ls-files.nul"
  : > "$out_list"
  if ! git --no-optional-locks --literal-pathspecs -c core.quotePath=false ls-files -z -- lean > "$ls_file"; then
    echo 'ci-packages: failed to list tracked Lean files under lean/' >&2
    return 1
  fi
  while IFS= read -r -d '' path; do
    case "$path" in
      lean/lakefile.lean|lean/Bootstrap.lean) continue ;;
      lean/*.lean)
        [[ -f "$path" && ! -L "$path" ]] || {
          echo "ci-packages: missing or non-regular tracked Lean file: $path" >&2
          return 1
        }
        rel="${path#lean/}"
        rel="${rel%.lean}"
        mod="${rel//\//.}"
        printf '%s\t%s\n' "$mod" "$path" >> "$out_list" ;;
    esac
  done < "$ls_file"
  local pkg_list_file="$scratch_dir/acorn.local-pkgs"
  list_present_local_packages > "$pkg_list_file" || return 1
  while IFS= read -r pkg; do
    [[ -n "$pkg" ]] || continue
    local_pkgs+=("$pkg")
  done < "$pkg_list_file"
  for pkg in "${local_pkgs[@]}"; do
    pkg_pfx="packages/${pkg}/"
    if ! git --no-optional-locks --literal-pathspecs -c core.quotePath=false ls-files -z -- "packages/${pkg}" > "$ls_file"; then
      echo "ci-packages: failed to list tracked Lean files under packages/${pkg}/" >&2
      return 1
    fi
    while IFS= read -r -d '' path; do
      case "$path" in
        "${pkg_pfx}lakefile.lean") continue ;;
        "${pkg_pfx}"*.lean)
          [[ -f "$path" && ! -L "$path" ]] || {
            echo "ci-packages: missing or non-regular tracked Lean file: $path" >&2
            return 1
          }
          rel="${path#"${pkg_pfx}"}"
          rel="${rel%.lean}"
          mod="${rel//\//.}"
          printf '%s\t%s\n' "$mod" "$path" >> "$out_list" ;;
      esac
    done < "$ls_file"
  done
  if [[ ! -s "$out_list" ]]; then
    echo 'ci-packages: no tracked Lean modules discovered under lean/ or packages/' >&2
    return 1
  fi
  if ! awk -F '\t' '{ if ($1 in seen) { print "ci-packages: duplicate Lean module across packages: " $1 > "/dev/stderr"; exit 1 } seen[$1] = 1 }' "$out_list"; then
    return 1
  fi
}

is_allowed_local_package() {
  local candidate="$1" allowed
  for allowed in "${LOCAL_WORKSPACE_PACKAGES[@]}"; do
    if [[ "$candidate" == "$allowed" ]]; then
      return 0
    fi
  done
  return 1
}

git_ls_tree_regular_blob_sha() {
  local commit_sha="$1" rel_path="$2" _out_var="$3"
  local entry='' meta='' entry_path='' mode='' obj_type='' blob_sha='' count=0
  ensure_scratch
  local tmp_ls="$scratch_dir/ls-tree.blob.nul"
  if ! git --no-optional-locks --literal-pathspecs -c core.quotePath=false ls-tree -z "$commit_sha" -- "$rel_path" > "$tmp_ls"; then
    return 1
  fi
  while IFS= read -r -d '' entry; do
    count=$((count + 1))
    meta="${entry%%$'\t'*}"
    entry_path="${entry#*$'\t'}"
    if [[ "$meta" == "$entry" || "$entry_path" != "$rel_path" ]]; then
      return 1
    fi
    IFS=' ' read -r mode obj_type blob_sha <<< "$meta"
    if [[ ( "$mode" != '100644' && "$mode" != '100755' ) || "$obj_type" != 'blob' || ! "$blob_sha" =~ ^[0-9a-f]{40}$ ]]; then
      return 1
    fi
  done < "$tmp_ls"
  if (( count != 1 )); then
    return 1
  fi
  printf -v "$_out_var" '%s' "$blob_sha"
}

git_ls_tree_path_absent() {
  local commit_sha="$1" rel_path="$2"
  ensure_scratch
  local tmp_ls="$scratch_dir/ls-tree.absent.nul"
  git --no-optional-locks --literal-pathspecs -c core.quotePath=false ls-tree -z "$commit_sha" -- "$rel_path" > "$tmp_ls" || return 1
  [[ ! -s "$tmp_ls" ]]
}

# Strict closed-subset structural TOML parser for packages/<pkg>/lakefile.toml.
# Emits canonical sorted non-globs records into out_nonglobs and sorted
# "<lean_lib_index>\t<literal_module_name>" records into out_globs.
# Fails closed (non-zero) on any out-of-subset syntax, NUL/control/non-ASCII
# byte, escape sequence, multiline/literal string, inline table, dotted/quoted
# table header, duplicate/conflicting key or table, wildcard/non-literal glob,
# duplicate glob entry, or parse anomaly.
parse_package_lakefile_toml() {
  local toml_file="$1" out_nonglobs="$2" out_globs="$3"
  [[ -f "$toml_file" && ! -L "$toml_file" ]] || return 1
  if [[ $(LC_ALL=C tr -cd '\000' < "$toml_file" | wc -c | awk '{print $1}') != '0' ]]; then
    echo "ci-packages: TOML parse fail-closed (${toml_file}): NUL byte present" >&2
    return 1
  fi
  ensure_scratch
  local raw_ng="$scratch_dir/toml.ng.raw"
  local raw_gl="$scratch_dir/toml.gl.raw"
  : > "$raw_ng"
  : > "$raw_gl"
  if ! LC_ALL=C awk -v in_path="$toml_file" -v out_ng="$raw_ng" -v out_gl="$raw_gl" '
    function fail(msg) {
      print "ci-packages: TOML parse fail-closed (" in_path "): " msg > "/dev/stderr"
      exit 2
    }
    function encode_scalar(tt, tv) {
      if (tt == "STR") {
        return "S:" tv
      }
      if (tt == "WORD") {
        if (tv == "true" || tv == "false") {
          return "B:" tv
        }
        if (tv == "0" || tv ~ /^-?[1-9][0-9]*$/) {
          return "I:" tv
        }
      }
      fail("unsupported scalar token outside closed TOML subset: " tv)
    }
    BEGIN {
      ntok = 0
      nlines = 0
      while ((rc = (getline line < in_path)) > 0) {
        nlines++
        sub(/\r$/, "", line)
        if (line ~ /[^ \t\040-\176]/) {
          fail("forbidden control or non-ASCII byte on line " nlines)
        }
        len = length(line)
        i = 1
        while (i <= len) {
          c = substr(line, i, 1)
          if (c == " " || c == "\t") {
            i++
            continue
          }
          if (c == "#") {
            break
          }
          if (c == "\"") {
            if (i + 2 <= len && substr(line, i, 3) == "\"\"\"") {
              fail("multiline string outside closed TOML subset on line " nlines)
            }
            j = i + 1
            sval = ""
            closed = 0
            while (j <= len) {
              ch = substr(line, j, 1)
              if (ch == "\\") {
                fail("backslash escape outside closed TOML subset on line " nlines)
              }
              if (ch == "\t") {
                fail("tab inside string outside closed TOML subset on line " nlines)
              }
              if (ch == "\"") {
                closed = 1
                break
              }
              sval = sval ch
              j++
            }
            if (!closed) {
              fail("unterminated string on line " nlines)
            }
            ntok++
            ttype[ntok] = "STR"
            tval[ntok] = sval
            tline[ntok] = nlines
            i = j + 1
            continue
          }
          if (c == "[" && i < len && substr(line, i + 1, 1) == "[") {
            ntok++
            ttype[ntok] = "LBRACK2"
            tval[ntok] = "[["
            tline[ntok] = nlines
            i += 2
            continue
          }
          if (c == "]" && i < len && substr(line, i + 1, 1) == "]") {
            ntok++
            ttype[ntok] = "RBRACK2"
            tval[ntok] = "]]"
            tline[ntok] = nlines
            i += 2
            continue
          }
          if (c == "[") {
            ntok++; ttype[ntok] = "LBRACK"; tval[ntok] = "["; tline[ntok] = nlines; i++; continue
          }
          if (c == "]") {
            ntok++; ttype[ntok] = "RBRACK"; tval[ntok] = "]"; tline[ntok] = nlines; i++; continue
          }
          if (c == "=") {
            ntok++; ttype[ntok] = "EQ"; tval[ntok] = "="; tline[ntok] = nlines; i++; continue
          }
          if (c == ",") {
            ntok++; ttype[ntok] = "COMMA"; tval[ntok] = ","; tline[ntok] = nlines; i++; continue
          }
          if (c == ".") {
            ntok++; ttype[ntok] = "DOT"; tval[ntok] = "."; tline[ntok] = nlines; i++; continue
          }
          if (c ~ /^[A-Za-z0-9_+-]$/) {
            j = i
            while (j <= len && substr(line, j, 1) ~ /^[A-Za-z0-9_+-]$/) {
              j++
            }
            ntok++
            ttype[ntok] = "WORD"
            tval[ntok] = substr(line, i, j - i)
            tline[ntok] = nlines
            i = j
            continue
          }
          fail("unsupported TOML character on line " nlines)
        }
        ntok++
        ttype[ntok] = "NL"
        tval[ntok] = ""
        tline[ntok] = nlines
      }
      close(in_path)
      if (rc < 0) {
        fail("failed to read TOML file")
      }

      ctx = "ROOT"
      ctx_kind = "ROOT"
      ctx_sec = ""
      ctx_idx = 0
      stmt_count = 0
      pos = 1

      while (pos <= ntok) {
        while (pos <= ntok && ttype[pos] == "NL") {
          pos++
        }
        if (pos > ntok) {
          break
        }
        if (ttype[pos] == "LBRACK") {
          pos++
          if (pos > ntok || ttype[pos] != "WORD" || tval[pos] !~ /^[A-Za-z0-9_-]+$/) {
            fail("invalid [table] header on line " tline[pos - 1])
          }
          sec = tval[pos]
          pos++
          if (pos > ntok || ttype[pos] != "RBRACK") {
            fail("expected closing ] on [table] header on line " tline[pos - 1])
          }
          pos++
          if (pos <= ntok && ttype[pos] != "NL") {
            fail("trailing token after [table] header on line " tline[pos])
          }
          if (pos <= ntok) pos++
          if ((sec in seen_table) || (sec in seen_aot) || (sec in root_top_seg)) {
            fail("duplicate or conflicting [table] header: " sec)
          }
          seen_table[sec] = 1
          ctx_kind = "TABLE"
          ctx_sec = sec
          ctx_idx = 0
          ctx = "TABLE\t" sec
          print "TABLE_HEADER\t" sec > out_ng
          stmt_count++
        } else if (ttype[pos] == "LBRACK2") {
          pos++
          if (pos > ntok || ttype[pos] != "WORD" || tval[pos] !~ /^[A-Za-z0-9_-]+$/) {
            fail("invalid [[table]] header on line " tline[pos - 1])
          }
          sec = tval[pos]
          pos++
          if (pos > ntok || ttype[pos] != "RBRACK2") {
            fail("expected closing ]] on [[table]] header on line " tline[pos - 1])
          }
          pos++
          if (pos <= ntok && ttype[pos] != "NL") {
            fail("trailing token after [[table]] header on line " tline[pos])
          }
          if (pos <= ntok) pos++
          if ((sec in seen_table) || (sec in root_top_seg)) {
            fail("conflicting [[table]] header: " sec)
          }
          seen_aot[sec] = 1
          aot_count[sec]++
          idx = aot_count[sec]
          ctx_kind = "AOT"
          ctx_sec = sec
          ctx_idx = idx
          ctx = "AOT\t" sec "\t" idx
          print "AOT_HEADER\t" sec "\t" idx > out_ng
          stmt_count++
        } else if (ttype[pos] == "WORD") {
          key_line = tline[pos]
          if (tval[pos] !~ /^[A-Za-z0-9_-]+$/) {
            fail("invalid bare key on line " key_line)
          }
          seg1 = tval[pos]
          full_key = seg1
          nsegs = 1
          segs[1] = seg1
          pos++
          while (pos <= ntok && ttype[pos] == "DOT") {
            pos++
            if (pos > ntok || ttype[pos] != "WORD" || tval[pos] !~ /^[A-Za-z0-9_-]+$/) {
              fail("invalid dotted key segment on line " key_line)
            }
            nsegs++
            segs[nsegs] = tval[pos]
            full_key = full_key "." tval[pos]
            pos++
          }
          if (pos > ntok || ttype[pos] != "EQ") {
            fail("expected = after key " full_key " on line " key_line)
          }
          pos++
          if (ctx_kind == "ROOT") {
            if ((seg1 in seen_table) || (seg1 in seen_aot)) {
              fail("top-level key collides with table: " seg1)
            }
            root_top_seg[seg1] = 1
          }
          pfx = ""
          for (k = 1; k <= nsegs; k++) {
            pfx = (k == 1) ? segs[k] : (pfx "." segs[k])
            if ((ctx SUBSEP pfx) in ctx_key) {
              fail("duplicate or conflicting key: " full_key)
            }
          }
          if ((ctx SUBSEP full_key) in ctx_prefix) {
            fail("key conflicts with earlier dotted prefix: " full_key)
          }
          ctx_key[ctx SUBSEP full_key] = 1
          pfx = ""
          for (k = 1; k < nsegs; k++) {
            pfx = (k == 1) ? segs[k] : (pfx "." segs[k])
            ctx_prefix[ctx SUBSEP pfx] = 1
          }
          if (pos > ntok || ttype[pos] == "NL") {
            fail("missing value for key " full_key " on line " key_line)
          }
          is_lib_globs = (ctx_kind == "AOT" && ctx_sec == "lean_lib" && full_key == "globs")
          if (ttype[pos] == "LBRACK") {
            pos++
            arr_len = 0
            while (1) {
              while (pos <= ntok && ttype[pos] == "NL") {
                pos++
              }
              if (pos > ntok) {
                fail("unterminated array for key " full_key)
              }
              if (ttype[pos] == "RBRACK") {
                pos++
                break
              }
              elem_type = ttype[pos]
              elem_raw = tval[pos]
              elem_enc = encode_scalar(elem_type, elem_raw)
              arr_len++
              pos++
              if (is_lib_globs) {
                if (elem_type != "STR") {
                  fail("non-string element in lean_lib globs")
                }
                if (elem_raw !~ /^[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*$/) {
                  fail("non-literal or wildcard module in lean_lib globs: " elem_raw)
                }
                if ((ctx_idx SUBSEP elem_raw) in seen_glob) {
                  fail("duplicate module in lean_lib globs: " elem_raw)
                }
                seen_glob[ctx_idx SUBSEP elem_raw] = 1
                print ctx_idx "\t" elem_raw > out_gl
              } else {
                print ctx "\t" full_key "\tARRAY_ELEM\t" arr_len "\t" elem_enc > out_ng
              }
              while (pos <= ntok && ttype[pos] == "NL") {
                pos++
              }
              if (pos > ntok) {
                fail("unterminated array for key " full_key)
              }
              if (ttype[pos] == "COMMA") {
                pos++
                continue
              }
              if (ttype[pos] == "RBRACK") {
                pos++
                break
              }
              fail("expected comma or closing ] in array for key " full_key)
            }
            if (is_lib_globs) {
              print ctx "\tglobs\tPRESENT" > out_ng
            } else {
              print ctx "\t" full_key "\tARRAY_LEN\t" arr_len > out_ng
            }
          } else {
            if (is_lib_globs) {
              fail("lean_lib globs must be an array")
            }
            val_enc = encode_scalar(ttype[pos], tval[pos])
            pos++
            print ctx "\t" full_key "\tSCALAR\t" val_enc > out_ng
          }
          if (pos <= ntok && ttype[pos] != "NL") {
            fail("trailing token after value for key " full_key " on line " tline[pos])
          }
          if (pos <= ntok) pos++
          stmt_count++
        } else {
          fail("unexpected token at statement start on line " tline[pos])
        }
      }
      close(out_ng)
      close(out_gl)
      if (stmt_count == 0) {
        fail("empty TOML file")
      }
      if (!(("ROOT" SUBSEP "name") in ctx_key)) {
        fail("missing top-level package name key")
      }
    }
  '; then
    return 1
  fi
  LC_ALL=C sort "$raw_ng" > "$out_nonglobs" || return 1
  LC_ALL=C sort -u "$raw_gl" > "$out_globs" || return 1
}

# Verify that packages/<pkg>/lakefile.toml exists as a regular blob at both
# base_commit and head_commit (with no shadowing lakefile.lean) and parses
# identically on every field except literal string additions/removals inside
# [[lean_lib]] globs = [...]. Writes unique added/removed literal module names
# to out_seeds_file and returns 0 only when the diff is strictly globs-only.
diff_package_lakefile_globs_only() {
  local base_commit="$1" head_commit="$2" pkg="$3" out_seeds_file="$4"
  local rel_toml="packages/${pkg}/lakefile.toml"
  local rel_lean="packages/${pkg}/lakefile.lean"
  local base_blob='' head_blob=''
  : > "$out_seeds_file"

  is_allowed_local_package "$pkg" || return 1
  [[ -f "$rel_toml" && ! -L "$rel_toml" ]] || return 1
  [[ ! -e "$rel_lean" && ! -L "$rel_lean" ]] || return 1
  git_ls_tree_path_absent "$base_commit" "$rel_lean" || return 1
  git_ls_tree_path_absent "$head_commit" "$rel_lean" || return 1
  git_ls_tree_regular_blob_sha "$base_commit" "$rel_toml" base_blob || return 1
  git_ls_tree_regular_blob_sha "$head_commit" "$rel_toml" head_blob || return 1

  ensure_scratch
  local base_toml="$scratch_dir/lakefile.${pkg}.base.toml"
  local head_toml="$scratch_dir/lakefile.${pkg}.head.toml"
  local base_ng="$scratch_dir/lakefile.${pkg}.base.ng"
  local head_ng="$scratch_dir/lakefile.${pkg}.head.ng"
  local base_gl="$scratch_dir/lakefile.${pkg}.base.gl"
  local head_gl="$scratch_dir/lakefile.${pkg}.head.gl"

  git --no-optional-locks cat-file blob "$base_blob" > "$base_toml" || return 1
  git --no-optional-locks cat-file blob "$head_blob" > "$head_toml" || return 1
  parse_package_lakefile_toml "$base_toml" "$base_ng" "$base_gl" || return 1
  parse_package_lakefile_toml "$head_toml" "$head_ng" "$head_gl" || return 1

  if ! cmp -s "$base_ng" "$head_ng"; then
    return 1
  fi

  awk -F '\t' '
    NR == FNR { base[$0] = 1; next }
    {
      if ($0 in base) {
        delete base[$0]
      } else {
        print $2
      }
    }
    END {
      for (k in base) {
        tab = index(k, "\t")
        if (tab > 0) print substr(k, tab + 1)
      }
    }
  ' "$base_gl" "$head_gl" | LC_ALL=C sort -u > "$out_seeds_file"
}

is_dirty_all_path() {
  local path="$1"
  case "$path" in
    lean/lakefile.lean|lean/lakefile.toml|lean/lake-manifest.json|\
    lean/lean-toolchain|lean/Bootstrap.lean|lean/no-comments.pin|lean/ci-packages.pin)
      return 0 ;;
    packages/*/lakefile.toml|packages/*/lakefile.lean|packages/*/lake-manifest.json|packages/*/lean-toolchain)
      return 0 ;;
    scripts/verify-candidate.sh)
      # Standalone candidate verifier; checked by verify.sh (admit-file + ShellCheck)
      # without affecting compiled Lean artifacts in lean/.lake/build.
      return 1 ;;
    scripts/*|.github/workflows/*)
      return 0 ;;
    lean/*.lean)
      return 1 ;;
    packages/acorn-contracts-exec/*.lean|packages/acorn-contracts-verif/*.lean|\
    packages/acorn-worlds/*.lean|packages/acorn-primitives/*.lean|packages/acorn-agent-v2/*.lean)
      return 1 ;;
    lean/AcornVerif/Intent/*.md|lean/AcornVerif/Targets/*.frame|\
    packages/acorn-contracts-verif/AcornContractsVerif/Targets/*.frame)
      return 1 ;;
    lean/*|packages/*)
      return 0 ;;
    *)
      return 1 ;;
  esac
}

compute_dirty_cone_internal() {
  local base_ref="$1" globs_pkgs_out="${2:-}"
  require_tools git awk sort cmp tr wc || return 1
  local base_commit head_commit merge_base path rel mod pkg pkg_glob_count
  base_commit=$(git --no-optional-locks rev-parse --verify "${base_ref}^{commit}") || {
    echo "ci-packages: invalid base commit: $base_ref" >&2
    return 1
  }
  head_commit=$(git --no-optional-locks rev-parse --verify 'HEAD^{commit}') || {
    echo 'ci-packages: invalid HEAD commit' >&2
    return 1
  }

  ensure_scratch
  local diff_file="$scratch_dir/dirty.diff.nul"
  local seeds_file="$scratch_dir/dirty.seeds"
  local pkg_seeds="$scratch_dir/dirty.pkg-globs.seeds"
  local mod_list="$scratch_dir/acorn.mods"
  local edges_file="$scratch_dir/acorn.edges"
  local dirty_out="$scratch_dir/dirty.out"
  : > "$seeds_file"
  if [[ -n "$globs_pkgs_out" ]]; then
    : > "$globs_pkgs_out"
  fi

  if ! merge_base=$(git --no-optional-locks merge-base "$base_commit" "$head_commit" 2>/dev/null) ||
      [[ ! "$merge_base" =~ ^[0-9a-f]{40}$ ]]; then
    echo "ci-packages: DIRTY=ALL (failed to resolve merge-base for ${base_commit}...${head_commit})" >&2
    printf 'DIRTY=ALL\n'
    return 0
  fi

  if ! git --no-optional-locks diff --name-only --no-renames -z "${merge_base}..${head_commit}" > "$diff_file"; then
    echo "ci-packages: DIRTY=ALL (git diff failed for ${merge_base}..${head_commit})" >&2
    printf 'DIRTY=ALL\n'
    return 0
  fi

  while IFS= read -r -d '' path; do
    if [[ "$path" == packages/*/lakefile.toml ]]; then
      rel="${path#packages/}"
      pkg="${rel%/lakefile.toml}"
      if [[ "$pkg" != */* ]] && is_allowed_local_package "$pkg" &&
          diff_package_lakefile_globs_only "$merge_base" "$head_commit" "$pkg" "$pkg_seeds"; then
        pkg_glob_count=$(wc -l < "$pkg_seeds" | awk '{print $1}')
        echo "ci-packages: globs-only ${path} diff (${pkg_glob_count} changed glob module(s)); seeding targeted dirty cone" >&2
        if [[ -s "$pkg_seeds" ]]; then
          cat "$pkg_seeds" >> "$seeds_file"
        fi
        if [[ -n "$globs_pkgs_out" ]]; then
          printf '%s\n' "$pkg" >> "$globs_pkgs_out"
        fi
        continue
      fi
      echo "ci-packages: DIRTY=ALL triggered by $path (non-globs change, new/removed package, or fail-closed TOML check)" >&2
      printf 'DIRTY=ALL\n'
      return 0
    fi
    if is_dirty_all_path "$path"; then
      echo "ci-packages: DIRTY=ALL triggered by $path" >&2
      printf 'DIRTY=ALL\n'
      return 0
    fi
    case "$path" in
      lean/*.lean)
        rel="${path#lean/}"
        rel="${rel%.lean}"
        mod="${rel//\//.}"
        printf '%s\n' "$mod" >> "$seeds_file" ;;
      packages/acorn-contracts-exec/*.lean|packages/acorn-contracts-verif/*.lean|\
      packages/acorn-worlds/*.lean|packages/acorn-primitives/*.lean|packages/acorn-agent-v2/*.lean)
        rel="${path#packages/*/}"
        rel="${rel%.lean}"
        mod="${rel//\//.}"
        printf '%s\n' "$mod" >> "$seeds_file" ;;
    esac
  done < "$diff_file"

  if [[ ! -s "$seeds_file" ]]; then
    printf 'DIRTY=NONE\n'
    return 0
  fi

  if ! build_acorn_module_list "$mod_list"; then
    echo 'ci-packages: DIRTY=ALL (failed to enumerate tracked Lean modules)' >&2
    printf 'DIRTY=ALL\n'
    return 0
  fi
  if ! extract_lean_imports "$mod_list" "$edges_file"; then
    echo 'ci-packages: DIRTY=ALL (Lean header import parse anomaly)' >&2
    printf 'DIRTY=ALL\n'
    return 0
  fi
  if ! bfs_closure "$edges_file" "$seeds_file" reverse "$dirty_out" || [[ ! -s "$dirty_out" ]]; then
    echo 'ci-packages: DIRTY=ALL (failed to compute reverse import closure)' >&2
    printf 'DIRTY=ALL\n'
    return 0
  fi
  cat "$dirty_out"
}

cmd_compute_dirty_cone() {
  if (( $# != 1 )); then
    usage
    exit 2
  fi
  compute_dirty_cone_internal "$1" || exit 1
}

# Compute NativeApp.Build's reverse-import closure over tracked workspace Lean
# modules. Shared between restore-main-base (which always excludes these modules
# because NativeApp.Build embeds build provenance via include_str) and local
# CI warm-cone preflight diagnostics.
compute_provenance_exclusion_closure_internal() {
  local out_file="$1" out_mod_list="${2:-}"
  require_tools git awk sort || return 1
  ensure_scratch
  local mod_list="${out_mod_list:-$scratch_dir/prov.mods}"
  local edges_file="$scratch_dir/prov.edges"
  local prov_seed="$scratch_dir/prov.seed"
  build_acorn_module_list "$mod_list" || return 1
  extract_lean_imports "$mod_list" "$edges_file" || return 1
  printf 'NativeApp.Build\n' > "$prov_seed"
  bfs_closure "$edges_file" "$prov_seed" reverse "$out_file" || return 1
}

cmd_compute_provenance_exclusions() {
  if (( $# != 0 )); then
    usage
    exit 2
  fi
  ensure_scratch
  local prov_out="$scratch_dir/prov.closure"
  compute_provenance_exclusion_closure_internal "$prov_out" || exit 1
  cat "$prov_out"
}

cmd_warm_single_stage_max_excluded() {
  if (( $# != 0 )); then
    usage
    exit 2
  fi
  if [[ ! "$WARM_SINGLE_STAGE_MAX_EXCLUDED_MODULES" =~ ^[1-9][0-9]*$ ]]; then
    echo "ci-packages: invalid WARM_SINGLE_STAGE_MAX_EXCLUDED_MODULES: ${WARM_SINGLE_STAGE_MAX_EXCLUDED_MODULES}" >&2
    exit 1
  fi
  printf '%s\n' "$WARM_SINGLE_STAGE_MAX_EXCLUDED_MODULES"
}

cmd_main_base_max_ancestors() {
  if (( $# != 0 )); then
    usage
    exit 2
  fi
  if [[ ! "$MAIN_BASE_MAX_ANCESTORS" =~ ^[1-9][0-9]*$ ]]; then
    echo "ci-packages: invalid MAIN_BASE_MAX_ANCESTORS: ${MAIN_BASE_MAX_ANCESTORS}" >&2
    exit 1
  fi
  printf '%s\n' "$MAIN_BASE_MAX_ANCESTORS"
}

finalize_mathlib_cone_metadata() {
  local _fmk_mods="$1" _fmk_tc_path="$2" _fmk_man_path="$3"
  local _fmk_out_tc="$4" _fmk_out_man="$5" _fmk_out_imp="$6" _fmk_out_tag="$7" _fmk_out_direct="${8:-}"
  [[ -f "$_fmk_tc_path" && ! -L "$_fmk_tc_path" ]] || {
    echo "ci-packages: missing regular file ${_fmk_tc_path}" >&2
    return 1
  }
  [[ -f "$_fmk_man_path" && ! -L "$_fmk_man_path" ]] || {
    echo "ci-packages: missing regular file ${_fmk_man_path}" >&2
    return 1
  }

  ensure_scratch
  local _fmk_edges _fmk_direct _fmk_tc _fmk_man _fmk_imp _fmk_tag_hex _fmk_subset_json
  _fmk_edges="$scratch_dir/cone.edges"
  _fmk_direct="${_fmk_out_direct:-$scratch_dir/cone.direct}"
  _fmk_subset_json="$scratch_dir/cone.manifest-subset.json"

  extract_lean_imports "$_fmk_mods" "$_fmk_edges" || return 1

  awk -F '\t' '
    $2 ~ /^(Mathlib|Batteries|Aesop|Qq|Plausible|ProofWidgets|ImportGraph|LeanSearchClient|Cli)(\.|$)/ {
      print $2
    }
  ' "$_fmk_edges" | LC_ALL=C sort -u > "$_fmk_direct" || return 1
  if [[ ! -s "$_fmk_direct" ]]; then
    echo 'ci-packages: no Mathlib-ecosystem imports found in tracked Lean sources' >&2
    return 1
  fi

  # Key acorn-mathlib-cone strictly on the closed Mathlib-cone package subset of
  # lean/lake-manifest.json (excluding independently packaged regula, lean-intent,
  # and local workspace path packages, while failing closed if any unknown package
  # enters lean/lake-manifest.json).
  if ! jq -Sce '
    def norm_name: (.name | gsub("^«|»$"; ""));
    def mathlib_set: ["mathlib", "batteries", "aesop", "Qq", "plausible", "proofwidgets", "importGraph", "LeanSearchClient", "Cli"];
    def tool_set: ["regula", "lean-intent"];
    def local_set: ["acorn-contracts-exec", "acorn-contracts-verif", "acorn-worlds", "acorn-primitives", "acorn-agent-v2"];
    def valid_pkg:
      (norm_name as $n |
        if ((mathlib_set | index($n)) != null) or ((tool_set | index($n)) != null) then
          .type == "git"
        elif (local_set | index($n)) != null then
          .type == "path" and
          .dir == ("../packages/" + $n) and
          ((.copy // false) == false) and
          ((.subDir // null) == null) and
          .configFile == "lakefile.toml" and
          .manifestFile == "lake-manifest.json"
        else
          false
        end);
    select(
      type == "object" and
      .version == "1.3.0" and
      .name == "acorn" and
      .packagesDir == ".lake/packages" and
      .lakeDir == ".lake" and
      (.packages | type == "array" and length > 0) and
      ([.packages[] | valid_pkg] | all) and
      ([.packages[] | norm_name] | index("mathlib") != null)
    ) |
    {
      version,
      name,
      packagesDir,
      lakeDir,
      fixedToolchain,
      packages: ([.packages[] | select((norm_name as $n | mathlib_set | index($n)) != null)] | sort_by(norm_name))
    }
  ' "$_fmk_man_path" > "$_fmk_subset_json"; then
    echo 'ci-packages: lean/lake-manifest.json failed closed-set Mathlib-cone subset projection' >&2
    return 1
  fi

  _fmk_tc=$(sha256_file "$_fmk_tc_path") || return 1
  _fmk_man=$(sha256_file "$_fmk_subset_json") || return 1
  _fmk_imp=$(sha256_file "$_fmk_direct") || return 1
  _fmk_tag_hex=$(printf '%s\n%s\n%s\n' "$_fmk_tc" "$_fmk_man" "$_fmk_imp" | sha256_stdin) || return 1

  printf -v "$_fmk_out_tc" '%s' "$_fmk_tc"
  printf -v "$_fmk_out_man" '%s' "$_fmk_man"
  printf -v "$_fmk_out_imp" '%s' "$_fmk_imp"
  printf -v "$_fmk_out_tag" 'cone-%s' "$_fmk_tag_hex"
}

compute_mathlib_cone_metadata() {
  local _cmk_out_tc="$1" _cmk_out_man="$2" _cmk_out_imp="$3" _cmk_out_tag="$4" _cmk_out_direct="${5:-}"
  require_tools git awk sort openssl jq || return 1
  ensure_scratch
  local _cmk_mods="$scratch_dir/cone.mods"
  build_acorn_module_list "$_cmk_mods" || return 1
  finalize_mathlib_cone_metadata "$_cmk_mods" 'lean/lean-toolchain' 'lean/lake-manifest.json' \
    "$_cmk_out_tc" "$_cmk_out_man" "$_cmk_out_imp" "$_cmk_out_tag" "$_cmk_out_direct"
}

compute_mathlib_cone_metadata_for_commit() {
  local _cmc_ref="$1" _cmc_out_tc="$2" _cmc_out_man="$3" _cmc_out_imp="$4" _cmc_out_tag="$5" _cmc_out_direct="${6:-}"
  require_tools git awk sort openssl jq tar find || return 1
  local _cmc_sha='' _cmc_tree='' _cmc_ls='' _cmc_mods=''
  local entry='' meta='' path='' mode='' obj_type='' rel='' pkg='' mod=''
  local -a archive_paths=('lean')

  _cmc_sha=$(git --no-optional-locks rev-parse --verify "${_cmc_ref}^{commit}") || {
    echo "ci-packages: invalid commit ref for mathlib-cone-key: ${_cmc_ref}" >&2
    return 1
  }
  if git --no-optional-locks cat-file -e "${_cmc_sha}:packages" 2>/dev/null; then
    archive_paths+=('packages')
  fi

  ensure_scratch
  _cmc_tree=$(mktemp -d "$scratch_dir/cone-commit.XXXXXX") || return 1
  _cmc_ls="$scratch_dir/cone-commit.ls.nul"
  _cmc_mods="$scratch_dir/cone-commit.mods"
  : > "$_cmc_mods"

  if ! git --no-optional-locks --literal-pathspecs -c core.quotePath=false ls-tree -r -z "$_cmc_sha" -- "${archive_paths[@]}" > "$_cmc_ls"; then
    echo "ci-packages: failed to list tracked tree for ${_cmc_sha}" >&2
    rm -rf -- "$_cmc_tree"
    return 1
  fi
  while IFS= read -r -d '' entry; do
    meta="${entry%%$'\t'*}"
    path="${entry#*$'\t'}"
    if [[ "$meta" == "$entry" ]]; then
      rm -rf -- "$_cmc_tree"
      return 1
    fi
    IFS=' ' read -r mode obj_type _ <<< "$meta"
    if [[ ( "$mode" != '100644' && "$mode" != '100755' ) || "$obj_type" != 'blob' ]]; then
      echo "ci-packages: refusing non-regular git tree entry at ${_cmc_sha}: ${path} (${mode} ${obj_type})" >&2
      rm -rf -- "$_cmc_tree"
      return 1
    fi
    case "$path" in
      packages/*)
        rel="${path#packages/}"
        pkg="${rel%%/*}"
        if [[ "$pkg" == "$rel" ]] || ! is_allowed_local_package "$pkg"; then
          echo "ci-packages: unadmitted entry under packages/ at ${_cmc_sha}: ${path}" >&2
          rm -rf -- "$_cmc_tree"
          return 1
        fi
        case "$path" in
          "packages/${pkg}/lakefile.lean") ;;
          "packages/${pkg}/"*.lean)
            rel="${path#"packages/${pkg}/"}"
            rel="${rel%.lean}"
            mod="${rel//\//.}"
            printf '%s\t%s/%s\n' "$mod" "$_cmc_tree" "$path" >> "$_cmc_mods" ;;
        esac ;;
      lean/lakefile.lean|lean/Bootstrap.lean) ;;
      lean/*.lean)
        rel="${path#lean/}"
        rel="${rel%.lean}"
        mod="${rel//\//.}"
        printf '%s\t%s/%s\n' "$mod" "$_cmc_tree" "$path" >> "$_cmc_mods" ;;
    esac
  done < "$_cmc_ls"

  if [[ ! -s "$_cmc_mods" ]]; then
    echo "ci-packages: no tracked Lean modules discovered at ${_cmc_sha}" >&2
    rm -rf -- "$_cmc_tree"
    return 1
  fi
  if ! awk -F '\t' '{ if ($1 in seen) { print "ci-packages: duplicate Lean module across packages: " $1 > "/dev/stderr"; exit 1 } seen[$1] = 1 }' "$_cmc_mods"; then
    rm -rf -- "$_cmc_tree"
    return 1
  fi

  if ! git --no-optional-locks archive --format=tar "$_cmc_sha" -- "${archive_paths[@]}" | tar --no-same-owner -xf - -C "$_cmc_tree"; then
    echo "ci-packages: failed to extract tracked tree for ${_cmc_sha}" >&2
    rm -rf -- "$_cmc_tree"
    return 1
  fi
  if ! verify_staged_tree_regular_only "$_cmc_tree"; then
    rm -rf -- "$_cmc_tree"
    return 1
  fi

  local rc=0
  finalize_mathlib_cone_metadata "$_cmc_mods" "${_cmc_tree}/lean/lean-toolchain" "${_cmc_tree}/lean/lake-manifest.json" \
    "$_cmc_out_tc" "$_cmc_out_man" "$_cmc_out_imp" "$_cmc_out_tag" "$_cmc_out_direct" || rc=$?
  rm -rf -- "$_cmc_tree"
  return "$rc"
}

cmd_mathlib_cone_key() {
  if (( $# > 1 )); then
    usage
    exit 2
  fi
  local tc_sha='' man_sha='' imp_sha='' cone_tag=''
  if (( $# == 0 )); then
    compute_mathlib_cone_metadata tc_sha man_sha imp_sha cone_tag || exit 1
  else
    compute_mathlib_cone_metadata_for_commit "$1" tc_sha man_sha imp_sha cone_tag || exit 1
  fi
  printf 'TOOLCHAIN_SHA256=%s\n' "$tc_sha"
  printf 'MANIFEST_SHA256=%s\n' "$man_sha"
  printf 'CONE_IMPORTS_SHA256=%s\n' "$imp_sha"
  printf 'MATHLIB_CONE_TAG=%s\n' "$cone_tag"
}

# Fetch a GHCR bearer token and write a 0600 curl header config file so secrets
# never appear on process command lines.
# mode:
#   pull      - anonymous read-only pull token (used by restore-* commands)
#   pull-auth - read-only pull token authenticated with GHCR_TOKEN/GITHUB_TOKEN
#               when set, falling back to anonymous (used by check-tag and verify-tag)
#   pull,push - write-scoped token requiring GHCR_TOKEN/GITHUB_TOKEN (push-oci only)
ghcr_fetch_auth_config() {
  local pkg="$1" mode="$2" out_cfg="$3"
  ensure_scratch
  local scope='pull' use_auth=0
  case "$mode" in
    pull)
      validate_pull_package_name "$pkg" || return 1
      scope='pull'
      use_auth=0 ;;
    pull-auth)
      validate_pull_package_name "$pkg" || return 1
      scope='pull'
      if [[ -n "${GHCR_TOKEN:-${GITHUB_TOKEN:-}}" ]]; then
        use_auth=1
      fi ;;
    pull,push)
      validate_package_name "$pkg" || return 1
      scope='pull,push'
      use_auth=1 ;;
    *)
      echo "ci-packages: unsupported GHCR auth mode: $mode" >&2
      return 1 ;;
  esac

  local token_url="https://ghcr.io/token?service=ghcr.io&scope=repository:${GHCR_OWNER}/${pkg}:${scope}"
  local resp_file="$scratch_dir/token.${pkg}.json"
  local cred_cfg='' token='' http_code=''

  if [[ "$use_auth" == 0 ]]; then
    http_code=$(curl --silent --show-error --proto '=https' --tlsv1.2 \
      --connect-timeout 10 --max-time 30 --retry 2 --retry-delay 2 \
      --output "$resp_file" -w '%{http_code}' "$token_url") || return 1
  else
    local raw_token="${GHCR_TOKEN:-${GITHUB_TOKEN:-}}"
    local raw_user="${GHCR_USER:-${GITHUB_ACTOR:-x-access-token}}"
    if [[ -z "$raw_token" ]]; then
      echo 'ci-packages: GHCR_TOKEN or GITHUB_TOKEN is required for authenticated GHCR access' >&2
      return 1
    fi
    if [[ "$raw_user" == *[$'\r\n"']* || "$raw_token" == *[$'\r\n"']* ]]; then
      echo 'ci-packages: invalid characters in GHCR credentials' >&2
      return 1
    fi
    cred_cfg="$scratch_dir/cred.${pkg}.cfg"
    (umask 077 && printf 'user = "%s:%s"\n' "$raw_user" "$raw_token" > "$cred_cfg")
    http_code=$(curl --silent --show-error --proto '=https' --tlsv1.2 \
      --connect-timeout 10 --max-time 30 --retry 2 --retry-delay 2 \
      --config "$cred_cfg" --output "$resp_file" -w '%{http_code}' "$token_url") || {
        rm -f -- "$cred_cfg"
        return 1
      }
    rm -f -- "$cred_cfg"
  fi

  if [[ "$http_code" == '401' || "$http_code" == '403' ]]; then
    return 3
  elif [[ "$http_code" != '200' ]]; then
    echo "ci-packages: GHCR token request returned HTTP $http_code for ${pkg} (${scope})" >&2
    return 1
  fi

  token=$(jq -er '.token | select(type == "string" and length > 0)' "$resp_file") || return 1
  if [[ "$token" == *[$'\r\n"']* ]]; then
    echo 'ci-packages: malformed GHCR bearer token' >&2
    return 1
  fi
  (umask 077 && printf 'header = "Authorization: Bearer %s"\n' "$token" > "$out_cfg")
}

# Returns 0 if manifest exists (assigning Docker-Content-Digest to the optional
# 4th output variable if present), returns 3 if HTTP 404/401/403 (uncreated
# package or absent tag), and returns 1 on transport/unexpected HTTP errors.
ghcr_head_manifest() {
  local _ghm_pkg="$1" _ghm_ref="$2" _ghm_auth="$3" _ghm_out_var="${4:-}"
  validate_package_tag "$_ghm_pkg" "$_ghm_ref" || return 1
  ensure_scratch
  local _ghm_hdr="$scratch_dir/head.${_ghm_pkg}.hdr"
  local _ghm_code='' _ghm_digest=''
  _ghm_code=$(curl --silent --show-error --proto '=https' --tlsv1.2 \
    --connect-timeout 10 --max-time 30 --retry 2 --retry-delay 2 \
    --head --config "$_ghm_auth" \
    -H "Accept: $OCI_MANIFEST_MEDIA_TYPE" \
    -D "$_ghm_hdr" -o /dev/null -w '%{http_code}' \
    "https://ghcr.io/v2/${GHCR_OWNER}/${_ghm_pkg}/manifests/${_ghm_ref}") || return 1

  if [[ "$_ghm_code" == '200' ]]; then
    _ghm_digest=$(awk 'tolower($1) == "docker-content-digest:" {gsub(/\r/, "", $2); print $2; exit}' "$_ghm_hdr")
    if [[ -n "$_ghm_out_var" ]]; then
      printf -v "$_ghm_out_var" '%s' "$_ghm_digest"
    fi
    return 0
  elif [[ "$_ghm_code" == '404' || "$_ghm_code" == '401' || "$_ghm_code" == '403' ]]; then
    return 3
  else
    echo "ci-packages: unexpected HTTP $_ghm_code checking ${_ghm_pkg}:${_ghm_ref}" >&2
    return 1
  fi
}

ghcr_refuse_existing_tag() {
  local pkg="$1" tag="$2" auth_cfg="$3" existing_digest='' head_rc=0
  ghcr_head_manifest "$pkg" "$tag" "$auth_cfg" existing_digest || head_rc=$?
  if [[ "$head_rc" == 0 ]]; then
    echo "ci-packages: refusing to overwrite existing immutable tag ${pkg}:${tag} (${existing_digest:-unknown})" >&2
    return 1
  elif [[ "$head_rc" != 3 ]]; then
    echo "ci-packages: failed to confirm absence of ${pkg}:${tag} before publish (rc=$head_rc)" >&2
    return 1
  fi
}

ghcr_get_manifest_by_digest() {
  local pkg="$1" digest="$2" auth_cfg="$3" out_file="$4" actual_hex='' expected_hex=''
  validate_pull_package_name "$pkg" || return 1
  [[ "$digest" =~ ^sha256:([0-9a-f]{64})$ ]] || {
    echo "ci-packages: invalid OCI manifest digest: $digest" >&2
    return 1
  }
  expected_hex="${BASH_REMATCH[1]}"
  curl --fail --silent --show-error --proto '=https' --tlsv1.2 \
    --connect-timeout 10 --max-time 60 --retry 2 --retry-delay 2 \
    --config "$auth_cfg" \
    -H "Accept: $OCI_MANIFEST_MEDIA_TYPE" \
    --output "$out_file" \
    "https://ghcr.io/v2/${GHCR_OWNER}/${pkg}/manifests/${digest}" || return 1
  actual_hex=$(sha256_file "$out_file") || return 1
  if [[ "$actual_hex" != "$expected_hex" ]]; then
    echo "ci-packages: manifest SHA-256 mismatch (got sha256:$actual_hex, expected $digest)" >&2
    return 1
  fi
}

ghcr_get_blob_by_digest() {
  local pkg="$1" digest="$2" expected_size="$3" auth_cfg="$4" out_file="$5"
  local actual_hex='' expected_hex='' actual_size=''
  validate_pull_package_name "$pkg" || return 1
  [[ "$digest" =~ ^sha256:([0-9a-f]{64})$ ]] || {
    echo "ci-packages: invalid OCI blob digest: $digest" >&2
    return 1
  }
  expected_hex="${BASH_REMATCH[1]}"
  [[ "$expected_size" =~ ^[1-9][0-9]*$ ]] || {
    echo "ci-packages: invalid OCI blob size: $expected_size" >&2
    return 1
  }
  # Deliberately omit --location-trusted so curl drops Authorization when GHCR
  # redirects blob downloads to signed CDN URLs.
  curl --fail --silent --show-error --location --proto '=https' --tlsv1.2 \
    --connect-timeout 15 --max-time 300 --retry 2 --retry-delay 2 \
    --config "$auth_cfg" \
    --output "$out_file" \
    "https://ghcr.io/v2/${GHCR_OWNER}/${pkg}/blobs/${digest}" || return 1
  actual_size=$(file_size_bytes "$out_file") || return 1
  if [[ "$actual_size" != "$expected_size" ]]; then
    echo "ci-packages: blob size mismatch (got $actual_size, expected $expected_size)" >&2
    return 1
  fi
  actual_hex=$(sha256_file "$out_file") || return 1
  if [[ "$actual_hex" != "$expected_hex" ]]; then
    echo "ci-packages: blob SHA-256 mismatch (got sha256:$actual_hex, expected $digest)" >&2
    return 1
  fi
}

parse_single_layer_manifest() {
  local _psl_file="$1" _psl_pkg="$2" _psl_expected_tag="$3" _psl_expected_rev="$4"
  local _psl_out_dig="$5" _psl_out_size="$6"
  local _psl_dig='' _psl_size='' _psl_rev='' _psl_expected_license=''

  validate_package_tag "$_psl_pkg" "$_psl_expected_tag" || return 1
  _psl_expected_license=$(package_license_spdx "$_psl_pkg") || return 1
  if [[ -n "$_psl_expected_rev" && ! "$_psl_expected_rev" =~ ^[0-9a-f]{40}$ ]]; then
    echo "ci-packages: invalid expected revision SHA: $_psl_expected_rev" >&2
    return 1
  fi

  if ! jq -e \
    --arg media_type "$OCI_MANIFEST_MEDIA_TYPE" \
    --arg artifact_type "$ARTIFACT_MEDIA_TYPE" \
    --arg cfg_media "$EMPTY_CONFIG_MEDIA_TYPE" \
    --arg cfg_digest "$EMPTY_CONFIG_DIGEST" \
    --arg layer_media "$LAYER_MEDIA_TYPE" \
    --arg layer_title "${_psl_pkg}.tar.zst" \
    --arg source "https://github.com/${GHCR_SOURCE_REPO}" \
    --arg pkg "$_psl_pkg" \
    --arg expected_tag "$_psl_expected_tag" \
    --arg expected_license "$_psl_expected_license" '
      type == "object" and
      .schemaVersion == 2 and
      .mediaType == $media_type and
      .artifactType == $artifact_type and
      (.config | type == "object" and
        .mediaType == $cfg_media and
        .digest == $cfg_digest and
        .size == 2) and
      (.layers | type == "array" and length == 1) and
      (.layers[0] | type == "object" and
        .mediaType == $layer_media and
        (.digest | type == "string") and
        (.size | type == "number" and . > 0 and (. == floor)) and
        (.annotations | type == "object" and
          .["org.opencontainers.image.title"] == $layer_title)) and
      (.annotations | type == "object" and
        .["org.opencontainers.image.source"] == $source and
        .["org.opencontainers.image.title"] == $pkg and
        .["org.opencontainers.image.version"] == $expected_tag and
        .["org.opencontainers.image.licenses"] == $expected_license and
        (.["org.opencontainers.image.revision"] | type == "string"))
    ' "$_psl_file" >/dev/null; then
    echo "ci-packages: OCI manifest envelope or annotations failed validation for ${_psl_pkg}:${_psl_expected_tag}" >&2
    return 1
  fi

  _psl_rev=$(jq -er '.annotations["org.opencontainers.image.revision"]' "$_psl_file") || return 1
  if [[ ! "$_psl_rev" =~ ^[0-9a-f]{40}$ ]]; then
    echo "ci-packages: invalid OCI manifest revision annotation: $_psl_rev" >&2
    return 1
  fi
  if [[ -n "$_psl_expected_rev" && "$_psl_rev" != "$_psl_expected_rev" ]]; then
    echo "ci-packages: OCI manifest revision mismatch (got $_psl_rev, expected $_psl_expected_rev)" >&2
    return 1
  fi

  _psl_dig=$(jq -er '.layers[0].digest' "$_psl_file") || return 1
  _psl_size=$(jq -er '.layers[0].size' "$_psl_file") || return 1
  [[ "$_psl_dig" =~ ^sha256:[0-9a-f]{64}$ && "$_psl_size" =~ ^[1-9][0-9]*$ ]] || {
    echo 'ci-packages: malformed OCI layer descriptor' >&2
    return 1
  }
  printf -v "$_psl_out_dig" '%s' "$_psl_dig"
  printf -v "$_psl_out_size" '%s' "$_psl_size"
}

# Safety and license-inclusion audit of tar.zst members (rejects absolute paths,
# "..", symlinks, hardlinks, special files, binaries, provenance files, paths
# outside the package's closed prefix, and missing or directory LICENSE entries
# in mathlib-cone archives).
audit_tar_zst() {
  local mode="$1" tar_zst="$2"
  [[ -f "$tar_zst" && ! -L "$tar_zst" ]] || {
    echo "ci-packages: archive is not a regular file: $tar_zst" >&2
    return 1
  }

  ensure_scratch
  local audit_dir tv_fifo tv_pid='' tv_rc=0 tf_rc=0
  audit_dir=$(mktemp -d "$scratch_dir/audit.XXXXXX") || return 1
  tv_fifo="$audit_dir/tv.fifo"
  if ! mkfifo "$tv_fifo"; then
    rm -rf -- "$audit_dir"
    return 1
  fi

  # Stream one zstd decompression into both tar -tvf (type/link check) and
  # tar -tf (exact path/allowlist/LICENSE check) concurrently.
  (
    set -euo pipefail
    trap - EXIT INT TERM
    { tar -tvf - && cat >/dev/null; } < "$tv_fifo" | awk -v mode="$mode" '
      BEGIN { count = 0; failed = 0 }
      {
        count++
        t = substr($0, 1, 1)
        if (t != "-" && t != "d") {
          print "ci-packages: refusing non-regular/non-dir tar entry: " $0 > "/dev/stderr"
          failed = 1
          exit 1
        }
        if (index($0, " -> ") > 0 || index($0, " link to ") > 0) {
          print "ci-packages: refusing symlink or hardlink tar entry: " $0 > "/dev/stderr"
          failed = 1
          exit 1
        }
        if (mode == "mathlib-cone" && t == "d" && $0 ~ /[ \t]lean\/\.lake\/packages\/[^\/]+\/LICENSE\/?$/) {
          print "ci-packages: refusing directory at LICENSE path: " $0 > "/dev/stderr"
          failed = 1
          exit 1
        }
        if (mode == "phase1-tools" && t == "d" && $0 ~ /[ \t]lean\/\.lake\/build\/bin\/(intent-check|frame-check)(\.trace)?\/?$/) {
          print "ci-packages: refusing directory at phase1-tools binary path: " $0 > "/dev/stderr"
          failed = 1
          exit 1
        }
        if (mode == "phase1-dep-libs" && t == "d" && $0 ~ /[ \t]lean\/\.lake\/packages\/(regula|lean-intent)\/\.lake\/build\/lib\/lean\/.*\.olean\/?$/) {
          print "ci-packages: refusing directory at phase1-dep-libs olean path: " $0 > "/dev/stderr"
          failed = 1
          exit 1
        }
      }
      END {
        if (failed) exit 1
        if (count == 0) {
          print "ci-packages: refusing empty tar archive" > "/dev/stderr"
          exit 1
        }
      }
    '
  ) &
  tv_pid=$!

  zstd -dc -- "$tar_zst" | tee "$tv_fifo" | { tar -tf - && cat >/dev/null; } | awk -v mode="$mode" '
    BEGIN {
      count = 0
      failed = 0
      pkg_pfx = "lean/.lake/packages/"
      pkg_pfx_len = length(pkg_pfx)
    }
    {
      count++
      p = $0
      if (p ~ /^\// || p ~ /(^|\/)\.\.(\/|$)/ || p ~ /\r/) {
        print "ci-packages: refusing unsafe tar path: " p > "/dev/stderr"
        failed = 1
        exit 1
      }
      if (mode == "main-base") {
        if (p !~ /^lean\/\.lake\/build\/(lib\/lean|ir)(\/.*)?$/ &&
            p !~ /^packages\/(acorn-contracts-exec|acorn-contracts-verif|acorn-worlds|acorn-primitives|acorn-agent-v2)\/\.lake\/build\/(lib\/lean|ir)(\/.*)?$/) {
          print "ci-packages: refusing out-of-scope main-base tar path: " p > "/dev/stderr"
          failed = 1
          exit 1
        }
        if (p ~ /(^|\/)bin(\/|$)/ || p ~ /\.rsp$/ || p ~ /native-provenance/ || p ~ /native-build-identity/ || p ~ /native-source-inventory/) {
          print "ci-packages: refusing forbidden main-base tar path: " p > "/dev/stderr"
          failed = 1
          exit 1
        }
      } else if (mode == "phase1-build") {
        if (p !~ /^lean\/\.lake\/build\/(lib\/lean|ir)(\/.*)?$/ &&
            p !~ /^packages\/(acorn-contracts-exec|acorn-contracts-verif|acorn-worlds|acorn-primitives|acorn-agent-v2)\/\.lake\/build(\/(lib\/lean|ir)(\/.*)?)?$/ &&
            p !~ /^lean\/\.lake\/build\/native-(provenance|source-inventory|build-identity)\.txt(\.(hash|trace))?$/ &&
            p !~ /^lean\/\.lake\/build\/bin\/checkpoint-sync(\.trace)?$/ &&
            p != "lean/.lake/build" &&
            p != "lean/.lake/build/" &&
            p != "lean/.lake/build/bin" &&
            p != "lean/.lake/build/bin/") {
          print "ci-packages: refusing out-of-scope phase1-build tar path: " p > "/dev/stderr"
          failed = 1
          exit 1
        }
        if (p ~ /\.rsp$/ || p ~ /(^|\/)\.git(\/|$)/) {
          print "ci-packages: refusing forbidden phase1-build tar path: " p > "/dev/stderr"
          failed = 1
          exit 1
        }
      } else if (mode == "phase1-tools") {
        if (p !~ /^lean\/\.lake\/build\/bin\/(intent-check|frame-check)(\.trace)?$/ &&
            p != "lean/.lake/build" &&
            p != "lean/.lake/build/" &&
            p != "lean/.lake/build/bin" &&
            p != "lean/.lake/build/bin/") {
          print "ci-packages: refusing out-of-scope phase1-tools tar path: " p > "/dev/stderr"
          failed = 1
          exit 1
        }
        if (p == "lean/.lake/build/bin/intent-check") {
          has_intent = 1
        }
        if (p == "lean/.lake/build/bin/frame-check") {
          has_frame = 1
        }
      } else if (mode == "phase1-dep-libs") {
        if (p !~ /^lean\/\.lake\/packages\/(regula|lean-intent)\/\.lake\/build(\/(lib(\/lean(\/.*)?)?|ir(\/.*)?))?$/) {
          print "ci-packages: refusing out-of-scope phase1-dep-libs tar path: " p > "/dev/stderr"
          failed = 1
          exit 1
        }
        if (p ~ /(^|\/)bin(\/|$)/ || p ~ /\.rsp$/ || p ~ /(^|\/)\.git(\/|$)/) {
          print "ci-packages: refusing forbidden phase1-dep-libs tar path: " p > "/dev/stderr"
          failed = 1
          exit 1
        }
        if (p == "lean/.lake/packages/regula/.lake/build/lib/lean/Regula/Contract.olean") {
          has_regula_contract = 1
        }
        if (p == "lean/.lake/packages/regula/.lake/build/lib/lean/Regula/Decision.olean") {
          has_regula_decision = 1
        }
        if (p == "lean/.lake/packages/regula/.lake/build/lib/lean/Regula/Load.olean") {
          has_regula_load = 1
        }
        if (p == "lean/.lake/packages/lean-intent/.lake/build/lib/lean/LeanIntent/Confirmation.olean") {
          has_li_conf = 1
        }
        if (p == "lean/.lake/packages/lean-intent/.lake/build/lib/lean/LeanIntent/Confirmation/Read.olean") {
          has_li_conf_read = 1
        }
      } else if (mode == "mathlib-cone") {
        if (p !~ /^lean\/\.lake\/packages\/(mathlib|batteries|aesop|Qq|plausible|proofwidgets|importGraph|LeanSearchClient|Cli)(\/.*)?$/) {
          print "ci-packages: refusing out-of-scope mathlib-cone tar path: " p > "/dev/stderr"
          failed = 1
          exit 1
        }
        if (p ~ /\/\.git(\/|$)/ || p ~ /\/\.lake\/build\/bin(\/|$)/ || p ~ /\.rsp$/) {
          print "ci-packages: refusing forbidden mathlib-cone tar path: " p > "/dev/stderr"
          failed = 1
          exit 1
        }
        rest = substr(p, pkg_pfx_len + 1)
        slash = index(rest, "/")
        pkg = (slash > 0) ? substr(rest, 1, slash - 1) : rest
        seen_pkg[pkg] = 1
        if (p == pkg_pfx pkg "/LICENSE") {
          has_license[pkg] = 1
        }
      } else {
        print "ci-packages: unknown tar audit mode: " mode > "/dev/stderr"
        failed = 1
        exit 1
      }
    }
    END {
      if (failed) exit 1
      if (count == 0) {
        print "ci-packages: refusing empty tar listing" > "/dev/stderr"
        exit 1
      }
      if (mode == "phase1-tools") {
        if (!has_intent) {
          print "ci-packages: phase1-tools archive is missing required lean/.lake/build/bin/intent-check" > "/dev/stderr"
          exit 1
        }
        if (!has_frame) {
          print "ci-packages: phase1-tools archive is missing required lean/.lake/build/bin/frame-check" > "/dev/stderr"
          exit 1
        }
      }
      if (mode == "phase1-dep-libs") {
        if (!has_regula_contract || !has_regula_decision || !has_regula_load) {
          print "ci-packages: phase1-dep-libs archive is missing required Regula .olean artifacts" > "/dev/stderr"
          exit 1
        }
        if (!has_li_conf || !has_li_conf_read) {
          print "ci-packages: phase1-dep-libs archive is missing required LeanIntent .olean artifacts" > "/dev/stderr"
          exit 1
        }
      }
      if (mode == "mathlib-cone") {
        if (!("mathlib" in has_license)) {
          print "ci-packages: mathlib-cone archive is missing required lean/.lake/packages/mathlib/LICENSE" > "/dev/stderr"
          exit 1
        }
        for (pkg in seen_pkg) {
          if (!(pkg in has_license)) {
            print "ci-packages: mathlib-cone archive is missing required " pkg_pfx pkg "/LICENSE" > "/dev/stderr"
            exit 1
          }
        }
      }
    }
  ' || tf_rc=$?
  wait "$tv_pid" || tv_rc=$?
  rm -rf -- "$audit_dir"
  if [[ "$tf_rc" != 0 || "$tv_rc" != 0 ]]; then
    return 1
  fi
}

verify_staged_tree_regular_only() {
  local stage_dir="$1" bad=''
  if ! bad=$(find "$stage_dir" \( -type l -o \( ! -type f ! -type d \) -o \( -type f -links +1 \) \) -print -quit); then
    echo "ci-packages: failed to audit staged entries under $stage_dir" >&2
    return 1
  fi
  if [[ -n "$bad" ]]; then
    echo "ci-packages: refusing staged non-regular or hardlinked entry: $bad" >&2
    return 1
  fi
}

PIN_TOOLCHAIN_SHA256=''
PIN_MANIFEST_SHA256=''
PIN_CONE_IMPORTS_SHA256=''
PIN_MATHLIB_CONE_DIGEST=''
PIN_REGULA_BUILD_VERSION=''
PIN_REGULA_BUILD_REV=''
PIN_REGULA_BUILD_DIGEST=''
PIN_LEAN_INTENT_BUILD_VERSION=''
PIN_LEAN_INTENT_BUILD_REV=''
PIN_LEAN_INTENT_BUILD_DIGEST=''

parse_ci_packages_pin() {
  local _pcp_path="$1"
  local _pcp_line _pcp_key _pcp_val
  local _pcp_repo='' _pcp_tc='' _pcp_man='' _pcp_imp='' _pcp_dig=''
  local _pcp_reg_repo='' _pcp_reg_ver='' _pcp_reg_rev='' _pcp_reg_dig=''
  local _pcp_li_repo='' _pcp_li_ver='' _pcp_li_rev='' _pcp_li_dig=''

  PIN_TOOLCHAIN_SHA256=''
  PIN_MANIFEST_SHA256=''
  PIN_CONE_IMPORTS_SHA256=''
  PIN_MATHLIB_CONE_DIGEST=''
  PIN_REGULA_BUILD_VERSION=''
  PIN_REGULA_BUILD_REV=''
  PIN_REGULA_BUILD_DIGEST=''
  PIN_LEAN_INTENT_BUILD_VERSION=''
  PIN_LEAN_INTENT_BUILD_REV=''
  PIN_LEAN_INTENT_BUILD_DIGEST=''

  if [[ -L "$_pcp_path" || ! -f "$_pcp_path" ]]; then
    return 1
  fi
  while IFS= read -r _pcp_line || [[ -n "$_pcp_line" ]]; do
    _pcp_line="${_pcp_line%$'\r'}"
    [[ -z "$_pcp_line" || "$_pcp_line" == \#* ]] && continue
    if [[ "$_pcp_line" != *=* ]]; then
      echo "ci-packages: malformed line in $_pcp_path" >&2
      return 1
    fi
    _pcp_key="${_pcp_line%%=*}"
    _pcp_val="${_pcp_line#*=}"
    case "$_pcp_key" in
      MATHLIB_CONE_REPO)
        [[ -z "$_pcp_repo" && "$_pcp_val" == "${GHCR_OWNER}/${PKG_MATHLIB_CONE}" ]] || {
          echo "ci-packages: unexpected MATHLIB_CONE_REPO in $_pcp_path" >&2
          return 1
        }
        _pcp_repo="$_pcp_val" ;;
      TOOLCHAIN_SHA256)
        [[ -z "$_pcp_tc" && "$_pcp_val" =~ ^[0-9a-f]{64}$ ]] || return 1
        _pcp_tc="$_pcp_val" ;;
      MANIFEST_SHA256)
        [[ -z "$_pcp_man" && "$_pcp_val" =~ ^[0-9a-f]{64}$ ]] || return 1
        _pcp_man="$_pcp_val" ;;
      CONE_IMPORTS_SHA256)
        [[ -z "$_pcp_imp" && "$_pcp_val" =~ ^[0-9a-f]{64}$ ]] || return 1
        _pcp_imp="$_pcp_val" ;;
      MATHLIB_CONE_DIGEST)
        [[ -z "$_pcp_dig" && "$_pcp_val" =~ ^sha256:[0-9a-f]{64}$ ]] || return 1
        _pcp_dig="$_pcp_val" ;;
      REGULA_BUILD_REPO)
        [[ -z "$_pcp_reg_repo" && "$_pcp_val" == "${GHCR_OWNER}/${PKG_REGULA_BUILD}" ]] || {
          echo "ci-packages: unexpected REGULA_BUILD_REPO in $_pcp_path" >&2
          return 1
        }
        _pcp_reg_repo="$_pcp_val" ;;
      REGULA_BUILD_VERSION)
        [[ -z "$_pcp_reg_ver" && "$_pcp_val" =~ ^v[0-9]+\.[0-9]+\.[0-9]+$ ]] || return 1
        _pcp_reg_ver="$_pcp_val" ;;
      REGULA_BUILD_REV)
        [[ -z "$_pcp_reg_rev" && "$_pcp_val" =~ ^[0-9a-f]{40}$ ]] || return 1
        _pcp_reg_rev="$_pcp_val" ;;
      REGULA_BUILD_DIGEST)
        [[ -z "$_pcp_reg_dig" && "$_pcp_val" =~ ^sha256:[0-9a-f]{64}$ ]] || return 1
        _pcp_reg_dig="$_pcp_val" ;;
      LEAN_INTENT_BUILD_REPO)
        [[ -z "$_pcp_li_repo" && "$_pcp_val" == "${GHCR_OWNER}/${PKG_LEAN_INTENT_BUILD}" ]] || {
          echo "ci-packages: unexpected LEAN_INTENT_BUILD_REPO in $_pcp_path" >&2
          return 1
        }
        _pcp_li_repo="$_pcp_val" ;;
      LEAN_INTENT_BUILD_VERSION)
        [[ -z "$_pcp_li_ver" && "$_pcp_val" =~ ^v[0-9]+\.[0-9]+\.[0-9]+$ ]] || return 1
        _pcp_li_ver="$_pcp_val" ;;
      LEAN_INTENT_BUILD_REV)
        [[ -z "$_pcp_li_rev" && "$_pcp_val" =~ ^[0-9a-f]{40}$ ]] || return 1
        _pcp_li_rev="$_pcp_val" ;;
      LEAN_INTENT_BUILD_DIGEST)
        [[ -z "$_pcp_li_dig" && "$_pcp_val" =~ ^sha256:[0-9a-f]{64}$ ]] || return 1
        _pcp_li_dig="$_pcp_val" ;;
      *)
        echo "ci-packages: unknown key in $_pcp_path: $_pcp_key" >&2
        return 1 ;;
    esac
  done < "$_pcp_path"

  [[ -n "$_pcp_repo" && -n "$_pcp_tc" && -n "$_pcp_man" && -n "$_pcp_imp" && -n "$_pcp_dig" &&
     -n "$_pcp_reg_repo" && -n "$_pcp_reg_ver" && -n "$_pcp_reg_rev" && -n "$_pcp_reg_dig" &&
     -n "$_pcp_li_repo" && -n "$_pcp_li_ver" && -n "$_pcp_li_rev" && -n "$_pcp_li_dig" ]] || {
    echo "ci-packages: incomplete pin file: $_pcp_path" >&2
    return 1
  }

  PIN_TOOLCHAIN_SHA256="$_pcp_tc"
  PIN_MANIFEST_SHA256="$_pcp_man"
  PIN_CONE_IMPORTS_SHA256="$_pcp_imp"
  PIN_MATHLIB_CONE_DIGEST="$_pcp_dig"
  PIN_REGULA_BUILD_VERSION="$_pcp_reg_ver"
  PIN_REGULA_BUILD_REV="$_pcp_reg_rev"
  PIN_REGULA_BUILD_DIGEST="$_pcp_reg_dig"
  PIN_LEAN_INTENT_BUILD_VERSION="$_pcp_li_ver"
  PIN_LEAN_INTENT_BUILD_REV="$_pcp_li_rev"
  PIN_LEAN_INTENT_BUILD_DIGEST="$_pcp_li_dig"
}

atomic_install_lake_build() {
  local dst_pkg="$1" src_build="$2" tmp_build=''
  check_workspace_dir_containment "$dst_pkg" require-present || return 1
  [[ -d "$src_build" && ! -L "$src_build" ]] || {
    echo "ci-packages: missing staged .lake/build directory: $src_build" >&2
    return 1
  }
  ensure_workspace_dir "$dst_pkg/.lake" || return 1
  if [[ -L "$dst_pkg/.lake/build" || ( -e "$dst_pkg/.lake/build" && ! -d "$dst_pkg/.lake/build" ) ]]; then
    echo "ci-packages: refusing non-directory or symlinked build target: $dst_pkg/.lake/build" >&2
    return 1
  fi
  tmp_build="$dst_pkg/.lake/.build-install.$$"
  if [[ -L "$tmp_build" || -e "$tmp_build" ]]; then
    rm -rf -- "$tmp_build"
  fi
  if ! mv -- "$src_build" "$tmp_build"; then
    rm -rf -- "$tmp_build"
    return 1
  fi
  if [[ -d "$dst_pkg/.lake/build" ]]; then
    rm -rf -- "$dst_pkg/.lake/build"
  fi
  if ! mv -- "$tmp_build" "$dst_pkg/.lake/build"; then
    rm -rf -- "$tmp_build"
    return 1
  fi
}

materialize_one_dep() {
  local dir_name="$1" url="$2" rev="$3" log_file="$4"
  local dst="lean/.lake/packages/${dir_name}"
  local created=0 cur_url='' cur_head='' fetched='' final_head=''

  if [[ -L "$dst" || ( -e "$dst" && ! -d "$dst" ) ]]; then
    echo "ci-packages: refusing symlinked or non-directory package path: $dst" >> "$log_file"
    return 1
  fi

  if [[ -d "$dst/.git" && ! -L "$dst/.git" ]]; then
    check_workspace_dir_containment "$dst" require-present >> "$log_file" 2>&1 || return 1
    cur_url=$(git --no-optional-locks -C "$dst" remote get-url origin 2>/dev/null || true)
    cur_head=$(git --no-optional-locks -C "$dst" rev-parse --verify -q 'HEAD^{commit}' 2>/dev/null || true)
    if [[ "$cur_url" == "$url" && "$cur_head" == "$rev" ]] &&
        git --no-optional-locks -C "$dst" -c core.symlinks=false diff --quiet HEAD -- 2>/dev/null; then
      return 0
    fi
    git -C "$dst" config core.symlinks false >> "$log_file" 2>&1 || return 1
    if [[ -n "$cur_url" ]]; then
      if [[ "$cur_url" != "$url" ]]; then
        git -C "$dst" remote set-url origin "$url" >> "$log_file" 2>&1 || return 1
      fi
    else
      git -C "$dst" remote add origin "$url" >> "$log_file" 2>&1 || return 1
    fi
  else
    if [[ -d "$dst" ]]; then
      check_workspace_dir_containment "$dst" require-present >> "$log_file" 2>&1 || return 1
      rm -rf -- "$dst"
    fi
    mkdir "$dst" || return 1
    created=1
    if ! git -c core.symlinks=false -C "$dst" init -q >> "$log_file" 2>&1 ||
        ! git -C "$dst" config core.symlinks false >> "$log_file" 2>&1 ||
        ! git -C "$dst" remote add origin "$url" >> "$log_file" 2>&1; then
      rm -rf -- "$dst"
      return 1
    fi
  fi

  if ! git -c core.symlinks=false -C "$dst" fetch --tags --force --filter=tree:0 origin "$rev" >> "$log_file" 2>&1; then
    [[ "$created" == 1 ]] && rm -rf -- "$dst"
    return 1
  fi
  fetched=$(git --no-optional-locks -C "$dst" rev-parse --verify -q 'FETCH_HEAD^{commit}' 2>/dev/null || true)
  if [[ "$fetched" != "$rev" ]]; then
    echo "ci-packages: FETCH_HEAD mismatch for ${dir_name} (got ${fetched:-empty}, expected ${rev})" >> "$log_file"
    [[ "$created" == 1 ]] && rm -rf -- "$dst"
    return 1
  fi
  if ! git -c core.symlinks=false -C "$dst" checkout -q --detach "$rev" -- >> "$log_file" 2>&1 ||
      ! git -c core.symlinks=false -C "$dst" clean -q -xf >> "$log_file" 2>&1; then
    [[ "$created" == 1 ]] && rm -rf -- "$dst"
    return 1
  fi
  if [[ "$created" == 0 && "$cur_head" != "$rev" && -d "$dst/.lake/build" && ! -L "$dst/.lake/build" ]]; then
    rm -rf -- "$dst/.lake/build"
  fi
  final_head=$(git --no-optional-locks -C "$dst" rev-parse --verify -q 'HEAD^{commit}' 2>/dev/null || true)
  if [[ "$final_head" != "$rev" ]]; then
    echo "ci-packages: HEAD verification failed for ${dir_name} (got ${final_head:-empty}, expected ${rev})" >> "$log_file"
    [[ "$created" == 1 ]] && rm -rf -- "$dst"
    return 1
  fi
}

cmd_materialize_deps() {
  if (( $# != 0 )); then
    usage
    exit 2
  fi
  require_tools git jq awk || return 1
  [[ -f lean/lake-manifest.json && ! -L lean/lake-manifest.json ]] || {
    echo 'ci-packages: missing regular file lean/lake-manifest.json' >&2
    return 1
  }

  ensure_scratch
  local deps_tsv="$scratch_dir/manifest.deps.tsv"
  local local_tsv="$scratch_dir/manifest.local.tsv"
  if ! jq -er '
    select(
      type == "object" and
      .version == "1.3.0" and
      .name == "acorn" and
      .packagesDir == ".lake/packages" and
      .lakeDir == ".lake" and
      (.packages | type == "array" and length > 0)
    ) |
    .packages[] |
    select(
      type == "object" and
      .type == "git" and
      .subDir == null and
      (.name | type == "string" and length > 0) and
      (.url | type == "string" and test("^https://[^[:space:]]+$")) and
      (.rev | type == "string" and test("^[0-9a-f]{40}$"))
    ) |
    [(.name | gsub("^«|»$"; "")), .url, .rev] | @tsv
  ' lean/lake-manifest.json > "$deps_tsv"; then
    echo 'ci-packages: lean/lake-manifest.json failed strict git dependency validation' >&2
    return 1
  fi
  if ! jq -r '
    def local_set: ["acorn-contracts-exec", "acorn-contracts-verif", "acorn-worlds", "acorn-primitives", "acorn-agent-v2"];
    select(
      type == "object" and
      .version == "1.3.0" and
      .name == "acorn" and
      .packagesDir == ".lake/packages" and
      .lakeDir == ".lake" and
      (.packages | type == "array" and length > 0)
    ) |
    .packages[] |
    select(.type == "path") |
    (.name | gsub("^«|»$"; "")) as $n |
    select(
      (local_set | index($n)) != null and
      .dir == ("../packages/" + $n) and
      ((.copy // false) == false) and
      ((.subDir // null) == null) and
      .configFile == "lakefile.toml" and
      .manifestFile == "lake-manifest.json"
    ) |
    [$n, .dir] | @tsv
  ' lean/lake-manifest.json > "$local_tsv"; then
    echo 'ci-packages: lean/lake-manifest.json failed strict local workspace dependency validation' >&2
    return 1
  fi

  local manifest_count parsed_count local_count total_validated local_dir local_rel
  manifest_count=$(jq -er '.packages | length' lean/lake-manifest.json) || return 1
  parsed_count=$(wc -l < "$deps_tsv" | awk '{print $1}')
  local_count=$(wc -l < "$local_tsv" | awk '{print $1}')
  total_validated=$((parsed_count + local_count))
  if [[ "$total_validated" != "$manifest_count" || "$parsed_count" == 0 ]]; then
    echo "ci-packages: unsupported entry in lean/lake-manifest.json (${total_validated}/${manifest_count} validated)" >&2
    return 1
  fi
  while IFS=$'\t' read -r local_dir local_rel; do
    [[ -n "$local_dir" ]] || continue
    check_workspace_dir_containment "packages/${local_dir}" require-present || return 1
    if [[ -e "packages/${local_dir}/.git" || -L "packages/${local_dir}/.git" ]]; then
      echo "ci-packages: local workspace package must not contain nested .git: packages/${local_dir}" >&2
      return 1
    fi
    if [[ ! -f "packages/${local_dir}/lakefile.toml" || -L "packages/${local_dir}/lakefile.toml" ]]; then
      echo "ci-packages: missing or non-regular packages/${local_dir}/lakefile.toml (${local_rel})" >&2
      return 1
    fi
  done < "$local_tsv"

  local ordered_tsv="$scratch_dir/manifest.deps.ordered.tsv"
  if ! awk -F '\t' '
    {
      dir = $1; url = $2; rev = $3
      if (dir == "" || dir == "." || dir == ".." || dir !~ /^[A-Za-z0-9._-]+$/) {
        print "ci-packages: unsafe package directory name in lake-manifest.json: " dir > "/dev/stderr"
        exit 1
      }
      if (dir in seen) {
        print "ci-packages: duplicate package directory in lake-manifest.json: " dir > "/dev/stderr"
        exit 1
      }
      seen[dir] = 1
      if (dir == "mathlib") {
        first = $0
      } else {
        rest[++n] = $0
      }
    }
    END {
      if (first != "") print first
      for (i = 1; i <= n; i++) print rest[i]
    }
  ' "$deps_tsv" > "$ordered_tsv"; then
    return 1
  fi

  ensure_workspace_dir 'lean/.lake/packages' || return 1

  local t0="$SECONDS" max_jobs=4 failed=0
  local -a slot_pids=() slot_names=() slot_logs=()
  local dir_name url rev log_file idx pid name rc

  reap_materialize_slots() {
    local -a next_pids=() next_names=() next_logs=()
    local s_idx s_pid s_name s_log s_rc
    for (( s_idx = 0; s_idx < ${#slot_pids[@]}; s_idx++ )); do
      s_pid="${slot_pids[$s_idx]}"
      s_name="${slot_names[$s_idx]}"
      s_log="${slot_logs[$s_idx]}"
      if job_is_running "$s_pid" "$scratch_dir/mat-jobs.tmp"; then
        next_pids+=("$s_pid")
        next_names+=("$s_name")
        next_logs+=("$s_log")
      else
        s_rc=0
        wait "$s_pid" || s_rc=$?
        if [[ "$s_rc" != 0 ]]; then
          echo "ci-packages: materialize-deps failed for ${s_name} (exit ${s_rc})" >&2
          if [[ -s "$s_log" ]]; then
            tail -n 20 "$s_log" >&2
          fi
          failed=1
        fi
      fi
    done
    slot_pids=("${next_pids[@]+"${next_pids[@]}"}")
    slot_names=("${next_names[@]+"${next_names[@]}"}")
    slot_logs=("${next_logs[@]+"${next_logs[@]}"}")
  }

  while IFS=$'\t' read -r dir_name url rev; do
    while (( ${#slot_pids[@]} >= max_jobs )); do
      sleep 0.1
      reap_materialize_slots
    done
    log_file="$scratch_dir/mat.${dir_name}.log"
    : > "$log_file"
    (
      trap - EXIT INT TERM
      materialize_one_dep "$dir_name" "$url" "$rev" "$log_file"
    ) &
    slot_pids+=("$!")
    slot_names+=("$dir_name")
    slot_logs+=("$log_file")
  done < "$ordered_tsv"

  for (( idx = 0; idx < ${#slot_pids[@]}; idx++ )); do
    pid="${slot_pids[$idx]}"
    name="${slot_names[$idx]}"
    log_file="${slot_logs[$idx]}"
    rc=0
    wait "$pid" || rc=$?
    if [[ "$rc" != 0 ]]; then
      echo "ci-packages: materialize-deps failed for ${name} (exit ${rc})" >&2
      if [[ -s "$log_file" ]]; then
        tail -n 20 "$log_file" >&2
      fi
      failed=1
    fi
  done

  if [[ "$failed" != 0 ]]; then
    return 1
  fi
  echo "ci-packages: materialized ${parsed_count} locked git dependencies in $((SECONDS - t0))s"
}

ghcr_fetch_sigstore_referrer_bundles() {
  local pkg="$1" manifest_digest="$2" auth_cfg="$3" out_dir="$4" out_list_file="$5"
  local manifest_hex='' index_file='' http_code='' ref_digests_file=''
  local ref_dig='' ref_manifest='' bundle_digest='' bundle_size='' bundle_file='' idx=0

  validate_package_name "$pkg" || return 1
  [[ "$manifest_digest" =~ ^sha256:([0-9a-f]{64})$ ]] || return 1
  manifest_hex="${BASH_REMATCH[1]}"

  ensure_scratch
  mkdir -p "$out_dir"
  : > "$out_list_file"
  index_file="$scratch_dir/referrers.${pkg}.index.json"
  ref_digests_file="$scratch_dir/referrers.${pkg}.digests"

  # GHCR exposes OCI artifact referrers pushed via actions/attest-build-provenance
  # (`push-to-registry: true`) under the OCI referrer tag fallback `sha256-<hex>`
  # (and standard OCI 1.1 `/referrers/<digest>` if supported).
  http_code=$(curl --silent --show-error --proto '=https' --tlsv1.2 \
    --connect-timeout 10 --max-time 30 --retry 2 --retry-delay 2 \
    --config "$auth_cfg" \
    -H "Accept: $OCI_INDEX_MEDIA_TYPE" \
    --output "$index_file" -w '%{http_code}' \
    "https://ghcr.io/v2/${GHCR_OWNER}/${pkg}/manifests/sha256-${manifest_hex}") || return 1
  if [[ "$http_code" == '404' ]]; then
    http_code=$(curl --silent --show-error --proto '=https' --tlsv1.2 \
      --connect-timeout 10 --max-time 30 --retry 2 --retry-delay 2 \
      --config "$auth_cfg" \
      -H "Accept: $OCI_INDEX_MEDIA_TYPE" \
      --output "$index_file" -w '%{http_code}' \
      "https://ghcr.io/v2/${GHCR_OWNER}/${pkg}/referrers/${manifest_digest}?artifactType=application%2Fvnd.dev.sigstore.bundle.v0.3%2Bjson") || return 1
  fi
  if [[ "$http_code" != '200' ]]; then
    return 1
  fi

  if ! jq -er \
    --arg manifest_media "$OCI_MANIFEST_MEDIA_TYPE" \
    --arg bundle_media "$SIGSTORE_BUNDLE_MEDIA_TYPE" \
    --arg pred_type "$SLSA_PROVENANCE_PREDICATE_TYPE" \
    --argjson max_refs "$MAX_SIGSTORE_REFERRERS" '
      select(type == "object" and .schemaVersion == 2 and (.manifests | type == "array")) |
      [ .manifests[] | select(
          type == "object" and
          .mediaType == $manifest_media and
          .artifactType == $bundle_media and
          (.digest | type == "string" and test("^sha256:[0-9a-f]{64}$")) and
          ((.annotations // {}) | type == "object" and
            .["dev.sigstore.bundle.predicateType"] == $pred_type)
        ) | .digest ] | unique | .[:$max_refs] | .[]
    ' "$index_file" > "$ref_digests_file" 2>/dev/null; then
    return 1
  fi

  while IFS= read -r ref_dig; do
    [[ -n "$ref_dig" ]] || continue
    idx=$((idx + 1))
    ref_manifest="$out_dir/ref-${idx}.manifest.json"
    if ! ghcr_get_manifest_by_digest "$pkg" "$ref_dig" "$auth_cfg" "$ref_manifest" 2>/dev/null; then
      continue
    fi
    if ! jq -e \
      --arg manifest_media "$OCI_MANIFEST_MEDIA_TYPE" \
      --arg bundle_media "$SIGSTORE_BUNDLE_MEDIA_TYPE" \
      --arg subj_digest "$manifest_digest" \
      --argjson max_bytes "$MAX_SIGSTORE_BUNDLE_BYTES" '
        type == "object" and
        .schemaVersion == 2 and
        .mediaType == $manifest_media and
        .artifactType == $bundle_media and
        (.subject | type == "object" and .digest == $subj_digest) and
        (.layers | type == "array" and length == 1) and
        (.layers[0] | type == "object" and
          .mediaType == $bundle_media and
          (.digest | type == "string" and test("^sha256:[0-9a-f]{64}$")) and
          (.size | type == "number" and . > 0 and (. == floor) and . <= $max_bytes))
      ' "$ref_manifest" >/dev/null 2>&1; then
      continue
    fi
    bundle_digest=$(jq -er '.layers[0].digest' "$ref_manifest" 2>/dev/null) || continue
    bundle_size=$(jq -er '.layers[0].size' "$ref_manifest" 2>/dev/null) || continue
    bundle_file="$out_dir/bundle-${idx}.sigstore.json"
    if ghcr_get_blob_by_digest "$pkg" "$bundle_digest" "$bundle_size" "$auth_cfg" "$bundle_file" 2>/dev/null; then
      printf '%s\n' "$bundle_file" >> "$out_list_file"
    fi
  done < "$ref_digests_file"

  [[ -s "$out_list_file" ]]
}

extract_verified_mathlib_cone_rev() {
  local att_json="$1" manifest_hex="$2"
  jq -er \
    --arg subj_name "ghcr.io/${GHCR_OWNER}/${PKG_MATHLIB_CONE}" \
    --arg manifest_hex "$manifest_hex" \
    --arg source_ref "$SIGNER_REF" \
    --arg source_repo_uri "https://github.com/${GHCR_SOURCE_REPO}" \
    --arg source_repo_id "$GHCR_SOURCE_REPO_ID" \
    --arg source_owner_id "$GHCR_SOURCE_OWNER_ID" \
    --arg signer_uri "https://github.com/${SIGNER_WORKFLOW}@${SIGNER_REF}" '
      select(type == "array" and length > 0) |
      [ .[] | select(
        ((.verificationResult.statement.subject // []) |
          any(.[]; .name == $subj_name and .digest.sha256 == $manifest_hex)) and
        (.verificationResult.signature.certificate.sourceRepositoryURI == $source_repo_uri) and
        (.verificationResult.signature.certificate.sourceRepositoryRef == $source_ref) and
        (.verificationResult.signature.certificate.sourceRepositoryIdentifier == $source_repo_id) and
        (.verificationResult.signature.certificate.sourceRepositoryOwnerIdentifier == $source_owner_id) and
        (.verificationResult.signature.certificate.buildSignerURI == $signer_uri) and
        (.verificationResult.signature.certificate.runnerEnvironment == "github-hosted") and
        (.verificationResult.signature.certificate.sourceRepositoryDigest | type == "string" and test("^[0-9a-f]{40}$")) and
        ((.verificationResult.signature.certificate.sourceRepositoryDigest) as $rev |
          ((.verificationResult.statement.predicate.buildDefinition.resolvedDependencies // []) |
            any(.[]; .digest.gitCommit == $rev)))
      ) | .verificationResult.signature.certificate.sourceRepositoryDigest ] |
      select(length > 0) | .[0]
    ' "$att_json" 2>/dev/null
}

# Verify Sigstore SLSA Provenance v1 attestation for acorn-mathlib-cone against
# the exact downloaded manifest bytes (whose local SHA-256 equals manifest_digest).
# Fetches the OCI referrer Sigstore bundle anonymously from GHCR first so CI jobs
# without GH_TOKEN verify without GitHub API credentials, falling back to the
# GitHub Attestations API only when gh has authentication. Checks immutable Fulcio
# OIDC repository/owner numeric IDs alongside subject name/digest, workflow URI,
# refs/heads/main, and github-hosted runner environment.
verify_mathlib_cone_attestation() {
  local _vmca_manifest_file="$1" _vmca_manifest_digest="$2" _vmca_auth_cfg="$3" _vmca_out_rev="$4"
  local _vmca_manifest_hex='' _vmca_bundles_dir='' _vmca_bundles_list=''
  local _vmca_att_json='' _vmca_gh_err='' _vmca_gh_cache='' _vmca_gh_state=''
  local _vmca_bundle_file='' _vmca_rev=''

  if ! command -v gh >/dev/null 2>&1; then
    echo 'ci-packages: gh CLI unavailable for Sigstore attestation verification' >&2
    return 1
  fi
  [[ "$_vmca_manifest_digest" =~ ^sha256:([0-9a-f]{64})$ ]] || return 1
  _vmca_manifest_hex="${BASH_REMATCH[1]}"

  ensure_scratch
  _vmca_bundles_dir="$scratch_dir/cone-bundles"
  _vmca_bundles_list="$scratch_dir/cone-bundles.list"
  _vmca_att_json="$scratch_dir/attestation.mathlib-cone.json"
  _vmca_gh_err="$scratch_dir/attestation.mathlib-cone.err"
  _vmca_gh_cache="$scratch_dir/gh-cache.mathlib-cone"
  _vmca_gh_state="$scratch_dir/gh-state.mathlib-cone"
  mkdir -p "$_vmca_gh_cache" "$_vmca_gh_state"
  : > "$_vmca_gh_err"

  if ghcr_fetch_sigstore_referrer_bundles "$PKG_MATHLIB_CONE" "$_vmca_manifest_digest" "$_vmca_auth_cfg" "$_vmca_bundles_dir" "$_vmca_bundles_list"; then
    while IFS= read -r _vmca_bundle_file; do
      [[ -f "$_vmca_bundle_file" && ! -L "$_vmca_bundle_file" ]] || continue
      if XDG_CACHE_HOME="$_vmca_gh_cache" XDG_STATE_HOME="$_vmca_gh_state" \
        gh attestation verify "$_vmca_manifest_file" \
          --bundle "$_vmca_bundle_file" \
          --repo "$GHCR_SOURCE_REPO" \
          --signer-workflow "$SIGNER_WORKFLOW" \
          --source-ref "$SIGNER_REF" \
          --deny-self-hosted-runners \
          --predicate-type "$SLSA_PROVENANCE_PREDICATE_TYPE" \
          --format json > "$_vmca_att_json" 2>"$_vmca_gh_err"; then
        if _vmca_rev=$(extract_verified_mathlib_cone_rev "$_vmca_att_json" "$_vmca_manifest_hex") &&
            [[ "$_vmca_rev" =~ ^[0-9a-f]{40}$ ]]; then
          printf -v "$_vmca_out_rev" '%s' "$_vmca_rev"
          return 0
        fi
      fi
    done < "$_vmca_bundles_list"
  fi

  if [[ -n "${GH_TOKEN:-${GITHUB_TOKEN:-}}" ]] || gh auth status >/dev/null 2>&1; then
    if XDG_CACHE_HOME="$_vmca_gh_cache" XDG_STATE_HOME="$_vmca_gh_state" \
      gh attestation verify "$_vmca_manifest_file" \
        --repo "$GHCR_SOURCE_REPO" \
        --signer-workflow "$SIGNER_WORKFLOW" \
        --source-ref "$SIGNER_REF" \
        --deny-self-hosted-runners \
        --predicate-type "$SLSA_PROVENANCE_PREDICATE_TYPE" \
        --format json > "$_vmca_att_json" 2>"$_vmca_gh_err"; then
      if _vmca_rev=$(extract_verified_mathlib_cone_rev "$_vmca_att_json" "$_vmca_manifest_hex") &&
          [[ "$_vmca_rev" =~ ^[0-9a-f]{40}$ ]]; then
        printf -v "$_vmca_out_rev" '%s' "$_vmca_rev"
        return 0
      fi
    fi
  fi

  if [[ -s "$_vmca_gh_err" ]]; then
    tail -n 5 "$_vmca_gh_err" >&2
  fi
  return 1
}

write_mathlib_cone_stamp() {
  local meta_file="$1"
  local tmp_stamp='' line='' k='' v=''
  local s_tc='' s_man='' s_imp='' s_tag='' s_dig='' s_via=''

  [[ -f "$meta_file" && ! -L "$meta_file" ]] || {
    echo "ci-packages: missing regular cone metadata file: $meta_file" >&2
    return 1
  }
  while IFS= read -r line || [[ -n "$line" ]]; do
    line="${line%$'\r'}"
    [[ -z "$line" ]] && continue
    [[ "$line" == *=* ]] || return 1
    k="${line%%=*}"
    v="${line#*=}"
    case "$k" in
      TOOLCHAIN_SHA256) [[ -z "$s_tc" && "$v" =~ ^[0-9a-f]{64}$ ]] || return 1; s_tc="$v" ;;
      MANIFEST_SHA256) [[ -z "$s_man" && "$v" =~ ^[0-9a-f]{64}$ ]] || return 1; s_man="$v" ;;
      CONE_IMPORTS_SHA256) [[ -z "$s_imp" && "$v" =~ ^[0-9a-f]{64}$ ]] || return 1; s_imp="$v" ;;
      MATHLIB_CONE_TAG) [[ -z "$s_tag" && "$v" =~ ^cone-[0-9a-f]{64}$ ]] || return 1; s_tag="$v" ;;
      MATHLIB_CONE_DIGEST) [[ -z "$s_dig" && "$v" =~ ^sha256:[0-9a-f]{64}$ ]] || return 1; s_dig="$v" ;;
      VERIFIED_VIA) [[ -z "$s_via" && ( "$v" == 'pin' || "$v" == 'sigstore' ) ]] || return 1; s_via="$v" ;;
      *) return 1 ;;
    esac
  done < "$meta_file"
  [[ -n "$s_tc" && -n "$s_man" && -n "$s_imp" && -n "$s_tag" && -n "$s_dig" && -n "$s_via" ]] || return 1

  ensure_workspace_dir 'lean/.lake/packages' || return 1
  if [[ -L "$CONE_STAMP_FILE" || ( -e "$CONE_STAMP_FILE" && ! -f "$CONE_STAMP_FILE" ) ]]; then
    echo "ci-packages: refusing symlinked or non-regular cone stamp path: $CONE_STAMP_FILE" >&2
    return 1
  fi
  tmp_stamp="lean/.lake/packages/.acorn-mathlib-cone.stamp.$$"
  if [[ -L "$tmp_stamp" || -e "$tmp_stamp" ]]; then
    rm -rf -- "$tmp_stamp"
  fi
  if ! printf 'TOOLCHAIN_SHA256=%s\nMANIFEST_SHA256=%s\nCONE_IMPORTS_SHA256=%s\nMATHLIB_CONE_TAG=%s\nMATHLIB_CONE_DIGEST=%s\nVERIFIED_VIA=%s\n' \
      "$s_tc" "$s_man" "$s_imp" "$s_tag" "$s_dig" "$s_via" > "$tmp_stamp"; then
    rm -f -- "$tmp_stamp"
    return 1
  fi
  if ! mv -f -- "$tmp_stamp" "$CONE_STAMP_FILE"; then
    rm -f -- "$tmp_stamp"
    return 1
  fi
}

fetch_and_stage_mathlib_cone() {
  local stage_dir="$1" out_tag_file="$2" out_digest_file="$3" out_meta_file="$4"
  local cur_tc='' cur_man='' cur_imp='' cur_tag=''
  if ! compute_mathlib_cone_metadata cur_tc cur_man cur_imp cur_tag; then
    echo 'ci-packages: failed to compute local Mathlib cone key; falling back to cold provision'
    return 1
  fi
  if [[ "$PIN_TOOLCHAIN_SHA256" != "$cur_tc" ||
        "$PIN_MANIFEST_SHA256" != "$cur_man" ]]; then
    echo "ci-packages: $PIN_FILE does not match current lean-toolchain/lake-manifest.json ($cur_tag); falling back to cold provision"
    return 1
  fi

  ensure_scratch
  local auth_cfg="$scratch_dir/auth.mathlib.cfg"
  local manifest_file="$scratch_dir/manifest.mathlib.json"
  local blob_file="$scratch_dir/mathlib-cone.tar.zst"
  local layer_digest='' layer_size=''
  local verified_via='' resolved_digest='' expected_rev='' head_rc=0

  if [[ "$PIN_CONE_IMPORTS_SHA256" == "$cur_imp" ]]; then
    verified_via='pin'
    resolved_digest="$PIN_MATHLIB_CONE_DIGEST"
  else
    verified_via='sigstore'
    echo "ci-packages: $PIN_FILE CONE_IMPORTS_SHA256 lags HEAD (${cur_tag}); resolving Sigstore-attested ${PKG_MATHLIB_CONE}:${cur_tag}"
  fi

  if ! ghcr_fetch_auth_config "$PKG_MATHLIB_CONE" pull "$auth_cfg"; then
    echo 'ci-packages: failed to obtain read-only GHCR pull token for acorn-mathlib-cone; falling back to cold provision'
    return 1
  fi

  if [[ "$verified_via" == 'sigstore' ]]; then
    ghcr_head_manifest "$PKG_MATHLIB_CONE" "$cur_tag" "$auth_cfg" resolved_digest || head_rc=$?
    if [[ "$head_rc" == 3 ]]; then
      echo "ci-packages: ${PKG_MATHLIB_CONE}:${cur_tag} not yet published in GHCR; falling back to cold provision"
      return 1
    elif [[ "$head_rc" != 0 || ! "$resolved_digest" =~ ^sha256:[0-9a-f]{64}$ ]]; then
      echo "ci-packages: failed to resolve immutable digest for ${PKG_MATHLIB_CONE}:${cur_tag}; falling back to cold provision"
      return 1
    fi
    if ! ghcr_get_manifest_by_digest "$PKG_MATHLIB_CONE" "$resolved_digest" "$auth_cfg" "$manifest_file"; then
      echo "ci-packages: failed to fetch verified manifest ${PKG_MATHLIB_CONE}@${resolved_digest}; falling back to cold provision"
      return 1
    fi
    if ! verify_mathlib_cone_attestation "$manifest_file" "$resolved_digest" "$auth_cfg" expected_rev; then
      echo "ci-packages: Sigstore provenance verification failed for ${PKG_MATHLIB_CONE}@${resolved_digest} (${cur_tag}); falling back to cold provision"
      return 1
    fi
    echo "ci-packages: verified Sigstore SLSA provenance for ${PKG_MATHLIB_CONE}@${resolved_digest} (commit ${expected_rev})"
  else
    if ! ghcr_get_manifest_by_digest "$PKG_MATHLIB_CONE" "$resolved_digest" "$auth_cfg" "$manifest_file"; then
      echo "ci-packages: failed to fetch verified manifest acorn-mathlib-cone@${resolved_digest}; falling back to cold provision"
      return 1
    fi
  fi

  if ! parse_single_layer_manifest "$manifest_file" "$PKG_MATHLIB_CONE" "$cur_tag" "$expected_rev" layer_digest layer_size; then
    echo "ci-packages: invalid or mismatched acorn-mathlib-cone manifest (expected ${cur_tag}); falling back to cold provision"
    return 1
  fi
  if ! ghcr_get_blob_by_digest "$PKG_MATHLIB_CONE" "$layer_digest" "$layer_size" "$auth_cfg" "$blob_file"; then
    echo "ci-packages: failed to fetch verified blob ${layer_digest}; falling back to cold provision"
    return 1
  fi
  if ! audit_tar_zst mathlib-cone "$blob_file"; then
    echo 'ci-packages: acorn-mathlib-cone archive failed safety audit; falling back to cold provision'
    return 1
  fi

  mkdir -p "$stage_dir"
  if ! zstd -dc -- "$blob_file" | tar --no-same-owner -xf - -C "$stage_dir"; then
    echo 'ci-packages: failed to unpack acorn-mathlib-cone into staging dir; falling back to cold provision'
    return 1
  fi
  if ! verify_staged_tree_regular_only "$stage_dir"; then
    echo 'ci-packages: staged acorn-mathlib-cone failed regular-file audit; falling back to cold provision'
    return 1
  fi
  if [[ ! -f "$stage_dir/lean/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean" ||
        ! -f "$stage_dir/lean/.lake/packages/mathlib/.lake/build/ir/Mathlib.c" ]]; then
    echo 'ci-packages: staged acorn-mathlib-cone lacks Mathlib.olean or ir/Mathlib.c; falling back to cold provision'
    return 1
  fi
  local expected_lean_ver='' staged_olean_ver=''
  if ! read_pinned_lean_version expected_lean_ver; then
    echo 'ci-packages: failed to read lean/lean-toolchain version; falling back to cold provision'
    return 1
  fi
  if ! read_olean_header_version "$stage_dir/lean/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean" staged_olean_ver ||
     [[ "$staged_olean_ver" != "$expected_lean_ver" ]]; then
    echo "ci-packages: staged acorn-mathlib-cone Mathlib.olean compiler version (${staged_olean_ver:-invalid}) does not match lean/lean-toolchain (${expected_lean_ver}); falling back to cold provision"
    return 1
  fi

  printf '%s\n' "$cur_tag" > "$out_tag_file"
  printf '%s\n' "$resolved_digest" > "$out_digest_file"
  printf 'TOOLCHAIN_SHA256=%s\nMANIFEST_SHA256=%s\nCONE_IMPORTS_SHA256=%s\nMATHLIB_CONE_TAG=%s\nMATHLIB_CONE_DIGEST=%s\nVERIFIED_VIA=%s\n' \
    "$cur_tc" "$cur_man" "$cur_imp" "$cur_tag" "$resolved_digest" "$verified_via" > "$out_meta_file"
}

install_staged_mathlib_cone() {
  local stage_dir="$1" _ismc_out_count="$2"
  if ! ensure_workspace_dir 'lean/.lake/packages'; then
    echo 'ci-packages: workspace lean/.lake/packages failed containment check; falling back to cold provision'
    return 1
  fi
  if [[ -L "$CONE_STAMP_FILE" || ( -e "$CONE_STAMP_FILE" && ! -f "$CONE_STAMP_FILE" ) ]]; then
    echo "ci-packages: refusing symlinked or non-regular cone stamp path: $CONE_STAMP_FILE; falling back to cold provision"
    return 1
  fi
  rm -f -- "$CONE_STAMP_FILE"

  local _ismc_pkg _ismc_src_pkg _ismc_dst_pkg _ismc_count=0
  for _ismc_pkg in mathlib "${MATHLIB_EXTRA_PKGS[@]}"; do
    _ismc_src_pkg="$stage_dir/lean/.lake/packages/$_ismc_pkg"
    _ismc_dst_pkg="lean/.lake/packages/$_ismc_pkg"
    if [[ -d "$_ismc_src_pkg" ]]; then
      if [[ -L "$_ismc_dst_pkg" || ( -e "$_ismc_dst_pkg" && ! -d "$_ismc_dst_pkg" ) ]]; then
        echo "ci-packages: refusing symlinked or non-directory destination $_ismc_dst_pkg; falling back to cold provision"
        return 1
      fi
      if [[ -d "$_ismc_dst_pkg/.git" && ! -L "$_ismc_dst_pkg/.git" ]]; then
        if [[ ! -f "$_ismc_dst_pkg/LICENSE" || -L "$_ismc_dst_pkg/LICENSE" || ! -s "$_ismc_dst_pkg/LICENSE" ]]; then
          echo "ci-packages: missing required regular LICENSE in materialized checkout $_ismc_dst_pkg; falling back to cold provision"
          return 1
        fi
        if [[ -d "$_ismc_src_pkg/.lake/build" && ! -L "$_ismc_src_pkg/.lake/build" ]]; then
          if ! atomic_install_lake_build "$_ismc_dst_pkg" "$_ismc_src_pkg/.lake/build"; then
            echo "ci-packages: failed to overlay .lake/build into $_ismc_dst_pkg; falling back to cold provision"
            return 1
          fi
          _ismc_count=$((_ismc_count + 1))
        fi
      else
        if [[ ! -f "$_ismc_src_pkg/LICENSE" || -L "$_ismc_src_pkg/LICENSE" || ! -s "$_ismc_src_pkg/LICENSE" ]]; then
          echo "ci-packages: staged package lacks required regular LICENSE: $_ismc_src_pkg/LICENSE"
          return 1
        fi
        rm -rf -- "$_ismc_dst_pkg"
        mv -- "$_ismc_src_pkg" "$_ismc_dst_pkg"
        _ismc_count=$((_ismc_count + 1))
      fi
    fi
  done

  printf -v "$_ismc_out_count" '%s' "$_ismc_count"
}

cmd_restore_mathlib_cone() {
  if (( $# != 0 )); then
    usage
    exit 2
  fi
  if [[ "$(uname -s)-$(uname -m)" != 'Linux-x86_64' ]]; then
    echo "ci-packages: skipping Linux-x86_64 ${PKG_MATHLIB_CONE} restore on $(uname -s)-$(uname -m)"
    return 0
  fi
  if [[ "${ACORN_DISABLE_GHCR_RESTORE:-0}" == '1' ]]; then
    echo "ci-packages: GHCR restore disabled (ACORN_DISABLE_GHCR_RESTORE=1); skipping ${PKG_MATHLIB_CONE}"
    return 0
  fi
  if [[ ! -e "$PIN_FILE" ]]; then
    echo "ci-packages: $PIN_FILE not present; falling back to cold provision"
    return 0
  fi
  if ! require_tools git awk sort openssl curl jq tar zstd find tee head od; then
    echo 'ci-packages: missing restore prerequisites; falling back to cold provision'
    return 0
  fi
  if ! parse_ci_packages_pin "$PIN_FILE"; then
    echo "ci-packages: $PIN_FILE is non-regular or malformed; falling back to cold provision"
    return 0
  fi

  ensure_scratch
  local stage_dir="$scratch_dir/stage-mathlib"
  local tag_file="$scratch_dir/mathlib.tag"
  local dig_file="$scratch_dir/mathlib.digest"
  local meta_file="$scratch_dir/mathlib.meta"
  local cur_tag='' resolved_digest='' restored_pkgs=0

  if ! fetch_and_stage_mathlib_cone "$stage_dir" "$tag_file" "$dig_file" "$meta_file"; then
    return 0
  fi
  IFS= read -r cur_tag < "$tag_file" || true
  IFS= read -r resolved_digest < "$dig_file" || true
  if ! install_staged_mathlib_cone "$stage_dir" restored_pkgs; then
    return 0
  fi
  if ! write_mathlib_cone_stamp "$meta_file"; then
    echo 'ci-packages: failed to record verified Mathlib cone stamp; falling back to cold provision'
    return 0
  fi

  echo "ci-packages: restored ${PKG_MATHLIB_CONE}@${resolved_digest} (${restored_pkgs} packages for ${cur_tag})"
}

read_manifest_dep_rev() {
  local target_dir="$1"
  [[ -f lean/lake-manifest.json && ! -L lean/lake-manifest.json ]] || return 1
  jq -er --arg dir "$target_dir" '
    select(type == "object" and (.packages | type == "array")) |
    [ .packages[] | select(
        type == "object" and
        .type == "git" and
        .subDir == null and
        ((.name | type == "string") and ((.name | gsub("^«|»$"; "")) == $dir)) and
        (.rev | type == "string" and test("^[0-9a-f]{40}$"))
      ) ] |
    select(length == 1) | .[0].rev
  ' lean/lake-manifest.json
}

audit_tool_build_tar_zst() {
  local tar_zst="$1"
  [[ -f "$tar_zst" && ! -L "$tar_zst" ]] || {
    echo "ci-packages: tool archive is not a regular file: $tar_zst" >&2
    return 1
  }

  ensure_scratch
  local audit_dir tv_fifo tv_pid='' tv_rc=0 tf_rc=0
  audit_dir=$(mktemp -d "$scratch_dir/tool-audit.XXXXXX") || return 1
  tv_fifo="$audit_dir/tv.fifo"
  if ! mkfifo "$tv_fifo"; then
    rm -rf -- "$audit_dir"
    return 1
  fi

  (
    set -euo pipefail
    trap - EXIT INT TERM
    { tar -tvf - && cat >/dev/null; } < "$tv_fifo" | awk '
      BEGIN { count = 0; failed = 0 }
      {
        count++
        t = substr($0, 1, 1)
        if (t != "-" && t != "d") {
          print "ci-packages: refusing non-regular/non-dir tool tar entry: " $0 > "/dev/stderr"
          failed = 1
          exit 1
        }
        if (index($0, " -> ") > 0 || index($0, " link to ") > 0) {
          print "ci-packages: refusing symlink or hardlink tool tar entry: " $0 > "/dev/stderr"
          failed = 1
          exit 1
        }
      }
      END {
        if (failed) exit 1
        if (count == 0) {
          print "ci-packages: refusing empty tool tar archive" > "/dev/stderr"
          exit 1
        }
      }
    '
  ) &
  tv_pid=$!

  zstd -dc -- "$tar_zst" | tee "$tv_fifo" | { tar -tf - && cat >/dev/null; } | awk '
    BEGIN { count = 0; failed = 0 }
    {
      count++
      p = $0
      if (p ~ /^\// || p ~ /(^|\/)\.\.(\/|$)/ || p ~ /\r/) {
        print "ci-packages: refusing unsafe tool tar path: " p > "/dev/stderr"
        failed = 1
        exit 1
      }
      if (p !~ /^\.lake\/build(\/.*)?$/) {
        print "ci-packages: refusing out-of-scope tool tar path: " p > "/dev/stderr"
        failed = 1
        exit 1
      }
      if (p ~ /\.rsp$/ || p ~ /(^|\/)\.git(\/|$)/ || p ~ /\.bc\.o(\.trace)?$/) {
        print "ci-packages: refusing forbidden tool tar path: " p > "/dev/stderr"
        failed = 1
        exit 1
      }
    }
    END {
      if (failed) exit 1
      if (count == 0) {
        print "ci-packages: refusing empty tool tar listing" > "/dev/stderr"
        exit 1
      }
    }
  ' || tf_rc=$?
  wait "$tv_pid" || tv_rc=$?
  rm -rf -- "$audit_dir"
  if [[ "$tf_rc" != 0 || "$tv_rc" != 0 ]]; then
    return 1
  fi
}

verify_tool_build_sha256_manifest() {
  local stage_dir="$1" sha_file="$2" expected_count="$3"
  local listed_paths="$scratch_dir/tool.listed.paths"
  local actual_paths="$scratch_dir/tool.actual.paths"
  local line_count=''

  if ! awk -v out_paths="$listed_paths" '
    BEGIN { count = 0; failed = 0 }
    {
      line = $0
      if (index(line, "\r") > 0) {
        print "ci-packages: CR character in sha256 manifest" > "/dev/stderr"
        failed = 1
        exit 1
      }
      if (length(line) < 67 || substr(line, 65, 2) != "  ") {
        print "ci-packages: malformed sha256 manifest line" > "/dev/stderr"
        failed = 1
        exit 1
      }
      h = substr(line, 1, 64)
      rel = substr(line, 67)
      if (h !~ /^[0-9a-f]+$/ || length(h) != 64) {
        print "ci-packages: invalid hex digest in sha256 manifest" > "/dev/stderr"
        failed = 1
        exit 1
      }
      if (rel ~ /^\// || rel ~ /(^|\/)\.\.(\/|$)/ || rel !~ /^\.lake\/build\/.+$/ || rel ~ /\.rsp$/) {
        print "ci-packages: unsafe or out-of-scope path in sha256 manifest: " rel > "/dev/stderr"
        failed = 1
        exit 1
      }
      if (rel in seen) {
        print "ci-packages: duplicate path in sha256 manifest: " rel > "/dev/stderr"
        failed = 1
        exit 1
      }
      seen[rel] = 1
      count++
      print rel > out_paths
    }
    END {
      close(out_paths)
      if (failed) exit 1
      if (count == 0) {
        print "ci-packages: empty sha256 manifest" > "/dev/stderr"
        exit 1
      }
    }
  ' "$sha_file"; then
    return 1
  fi

  LC_ALL=C sort -o "$listed_paths" "$listed_paths"
  line_count=$(wc -l < "$listed_paths" | awk '{print $1}')
  if [[ "$line_count" != "$expected_count" ]]; then
    echo "ci-packages: sha256 manifest file count mismatch (got $line_count, expected $expected_count)" >&2
    return 1
  fi

  (cd "$stage_dir" && find .lake/build -type f -print | LC_ALL=C sort) > "$actual_paths" || return 1
  if ! cmp -s "$listed_paths" "$actual_paths"; then
    echo 'ci-packages: unpacked tool build file inventory does not match sha256 manifest' >&2
    return 1
  fi

  if command -v sha256sum >/dev/null 2>&1; then
    (cd "$stage_dir" && sha256sum --check --strict --status "$sha_file") || {
      echo 'ci-packages: unpacked tool build failed per-file sha256sum verification' >&2
      return 1
    }
  elif command -v shasum >/dev/null 2>&1; then
    (cd "$stage_dir" && shasum -a 256 --check --status "$sha_file") || {
      echo 'ci-packages: unpacked tool build failed per-file shasum verification' >&2
      return 1
    }
  else
    local line expected_hash rel_path actual_hash
    while IFS= read -r line; do
      expected_hash="${line:0:64}"
      rel_path="${line:66}"
      actual_hash=$(sha256_file "${stage_dir}/${rel_path}") || return 1
      if [[ "$actual_hash" != "$expected_hash" ]]; then
        echo "ci-packages: unpacked file SHA-256 mismatch: $rel_path" >&2
        return 1
      fi
    done < "$sha_file"
  fi
}

fetch_and_stage_tool_build() {
  local pkg="$1" dep_dir="$2" source_repo="$3" pin_ver="$4" pin_rev="$5" pin_digest="$6" stage_dir="$7"
  local manifest_rev='' local_toolchain=''
  local ver_bare="${pin_ver#v}"

  if ! manifest_rev=$(read_manifest_dep_rev "$dep_dir") || [[ "$manifest_rev" != "$pin_rev" ]]; then
    echo "ci-packages: lake-manifest.json rev for ${dep_dir} (${manifest_rev:-missing}) does not match pin (${pin_rev}); falling back to cold build"
    return 1
  fi
  [[ -f lean/lean-toolchain && ! -L lean/lean-toolchain ]] || {
    echo 'ci-packages: missing regular file lean/lean-toolchain' >&2
    return 1
  }
  local_toolchain=$(tr -d ' \t\r\n' < lean/lean-toolchain)
  [[ -n "$local_toolchain" ]] || return 1

  ensure_scratch
  local auth_cfg="$scratch_dir/auth.${pkg}.cfg"
  local manifest_file="$scratch_dir/manifest.${pkg}.json"
  local cfg_file="$scratch_dir/config.${pkg}.json"
  local tar_file="$scratch_dir/${pkg}.tar.zst"
  local sha_file="$scratch_dir/${pkg}.sha256"

  if ! ghcr_fetch_auth_config "$pkg" pull "$auth_cfg"; then
    echo "ci-packages: failed to obtain read-only GHCR pull token for ${pkg}; falling back to cold build"
    return 1
  fi
  if ! ghcr_get_manifest_by_digest "$pkg" "$pin_digest" "$auth_cfg" "$manifest_file"; then
    echo "ci-packages: failed to fetch verified manifest ${pkg}@${pin_digest}; falling back to cold build"
    return 1
  fi

  local expected_artifact_type="application/vnd.rbeauchamp.${pkg}.v1"
  local expected_cfg_media="application/vnd.rbeauchamp.${pkg}.config.v1+json"
  local expected_tar_media="application/vnd.rbeauchamp.${pkg}.v1+tar+zstd"
  local expected_source_url="https://github.com/${source_repo}"

  if ! jq -e \
    --arg media_type "$OCI_MANIFEST_MEDIA_TYPE" \
    --arg artifact_type "$expected_artifact_type" \
    --arg cfg_media "$expected_cfg_media" \
    --arg tar_media "$expected_tar_media" \
    --arg tar_title "${pkg}.tar.zst" \
    --arg sha_title "${pkg}.sha256" \
    --arg rev "$pin_rev" \
    --arg source "$expected_source_url" \
    --arg ver "$pin_ver" \
    --arg ver_bare "$ver_bare" '
      type == "object" and
      .schemaVersion == 2 and
      .mediaType == $media_type and
      .artifactType == $artifact_type and
      (.config | type == "object" and
        .mediaType == $cfg_media and
        (.digest | type == "string" and test("^sha256:[0-9a-f]{64}$")) and
        (.size | type == "number" and . > 0 and (. == floor))) and
      (.layers | type == "array" and length == 2) and
      (.layers[0] | type == "object" and
        .mediaType == $tar_media and
        (.digest | type == "string" and test("^sha256:[0-9a-f]{64}$")) and
        (.size | type == "number" and . > 0 and (. == floor)) and
        (.annotations | type == "object" and
          .["org.opencontainers.image.title"] == $tar_title)) and
      (.layers[1] | type == "object" and
        .mediaType == "text/plain" and
        (.digest | type == "string" and test("^sha256:[0-9a-f]{64}$")) and
        (.size | type == "number" and . > 0 and (. == floor)) and
        (.annotations | type == "object" and
          .["org.opencontainers.image.title"] == $sha_title)) and
      (.annotations | type == "object" and
        .["org.opencontainers.image.revision"] == $rev and
        .["org.opencontainers.image.source"] == $source and
        .["org.opencontainers.image.licenses"] == "MIT" and
        (((.["org.opencontainers.image.version"] // null) == null) or
          .["org.opencontainers.image.version"] == $ver_bare or
          .["org.opencontainers.image.version"] == $ver))
    ' "$manifest_file" >/dev/null; then
    echo "ci-packages: OCI manifest failed validation for ${pkg}:${pin_ver}@${pin_digest}" >&2
    return 1
  fi

  local cfg_digest cfg_size tar_digest tar_size sha_digest sha_size
  cfg_digest=$(jq -er '.config.digest' "$manifest_file") || return 1
  cfg_size=$(jq -er '.config.size' "$manifest_file") || return 1
  tar_digest=$(jq -er '.layers[0].digest' "$manifest_file") || return 1
  tar_size=$(jq -er '.layers[0].size' "$manifest_file") || return 1
  sha_digest=$(jq -er '.layers[1].digest' "$manifest_file") || return 1
  sha_size=$(jq -er '.layers[1].size' "$manifest_file") || return 1

  if ! ghcr_get_blob_by_digest "$pkg" "$cfg_digest" "$cfg_size" "$auth_cfg" "$cfg_file"; then
    echo "ci-packages: failed to fetch verified config blob for ${pkg}" >&2
    return 1
  fi

  local tar_hex="${tar_digest#sha256:}"
  local sha_hex="${sha_digest#sha256:}"
  if ! jq -e \
    --arg repo "$source_repo" \
    --arg rev "$pin_rev" \
    --arg toolchain "$local_toolchain" \
    --arg ver "$pin_ver" \
    --arg ver_bare "$ver_bare" \
    --arg tar_name "${pkg}.tar.zst" \
    --arg tar_media "$expected_tar_media" \
    --arg tar_hex "$tar_hex" \
    --argjson tar_size "$tar_size" \
    --arg sha_name "${pkg}.sha256" \
    --arg sha_hex "$sha_hex" \
    --argjson sha_size "$sha_size" '
      type == "object" and
      .schema_version == 1 and
      .platform == "linux-x86_64" and
      .repository == $repo and
      .commit == $rev and
      .lean_toolchain == $toolchain and
      (.file_count | type == "number" and . > 0 and (. == floor)) and
      (((.version // null) == null) or .version == $ver_bare or .version == $ver) and
      (.archive | type == "object" and
        .filename == $tar_name and
        .media_type == $tar_media and
        .sha256 == $tar_hex and
        .size == $tar_size) and
      (.files_sha256_manifest | type == "object" and
        .filename == $sha_name and
        .media_type == "text/plain" and
        .sha256 == $sha_hex and
        .size == $sha_size)
    ' "$cfg_file" >/dev/null; then
    echo "ci-packages: OCI config failed validation for ${pkg}:${pin_ver}" >&2
    return 1
  fi

  local file_count
  file_count=$(jq -er '.file_count' "$cfg_file") || return 1

  if ! ghcr_get_blob_by_digest "$pkg" "$tar_digest" "$tar_size" "$auth_cfg" "$tar_file"; then
    echo "ci-packages: failed to fetch verified archive blob for ${pkg}" >&2
    return 1
  fi
  if ! ghcr_get_blob_by_digest "$pkg" "$sha_digest" "$sha_size" "$auth_cfg" "$sha_file"; then
    echo "ci-packages: failed to fetch verified sha256 manifest blob for ${pkg}" >&2
    return 1
  fi

  if ! audit_tool_build_tar_zst "$tar_file"; then
    echo "ci-packages: ${pkg} archive failed safety audit" >&2
    return 1
  fi

  mkdir -p "$stage_dir"
  if ! zstd -dc -- "$tar_file" | tar --no-same-owner -xf - -C "$stage_dir"; then
    echo "ci-packages: failed to unpack ${pkg} into staging dir" >&2
    return 1
  fi
  if ! verify_staged_tree_regular_only "$stage_dir"; then
    echo "ci-packages: staged ${pkg} failed regular-file audit" >&2
    return 1
  fi
  if [[ ! -d "$stage_dir/.lake/build" || -L "$stage_dir/.lake/build" ]]; then
    echo "ci-packages: staged ${pkg} lacks .lake/build directory" >&2
    return 1
  fi
  if ! verify_tool_build_sha256_manifest "$stage_dir" "$sha_file" "$file_count"; then
    echo "ci-packages: staged ${pkg} failed per-file SHA-256 verification" >&2
    return 1
  fi
  if [[ "$dep_dir" == 'regula' ]]; then
    if [[ ! -f "$stage_dir/.lake/build/bin/lint" || -L "$stage_dir/.lake/build/bin/lint" || ! -x "$stage_dir/.lake/build/bin/lint" ]]; then
      echo 'ci-packages: staged regula-build lacks executable regular .lake/build/bin/lint' >&2
      return 1
    fi
    if [[ ! -f "$stage_dir/.lake/build/bin/verify_shards" || -L "$stage_dir/.lake/build/bin/verify_shards" || ! -x "$stage_dir/.lake/build/bin/verify_shards" ]]; then
      echo 'ci-packages: staged regula-build lacks executable regular .lake/build/bin/verify_shards' >&2
      return 1
    fi
  fi
}

install_staged_tool_build() {
  local dep_dir="$1" stage_dir="$2"
  local dst_pkg="lean/.lake/packages/${dep_dir}"
  if [[ ! -d "$dst_pkg/.git" || -L "$dst_pkg/.git" ]]; then
    echo "ci-packages: materialized git checkout required before installing ${dep_dir} build: $dst_pkg" >&2
    return 1
  fi
  atomic_install_lake_build "$dst_pkg" "$stage_dir/.lake/build"
}

cmd_restore_tool_builds() {
  if (( $# != 0 )); then
    usage
    exit 2
  fi
  if [[ "$(uname -s)-$(uname -m)" != 'Linux-x86_64' ]]; then
    echo "ci-packages: skipping Linux-x86_64 tool build restore on $(uname -s)-$(uname -m)"
    return 0
  fi
  if [[ "${ACORN_DISABLE_GHCR_RESTORE:-0}" == '1' ]]; then
    echo 'ci-packages: GHCR restore disabled (ACORN_DISABLE_GHCR_RESTORE=1); skipping tool builds'
    return 0
  fi
  if [[ ! -e "$PIN_FILE" ]]; then
    echo "ci-packages: $PIN_FILE not present; falling back to cold tool builds"
    return 0
  fi
  if ! require_tools git awk sort openssl curl jq tar zstd find tee; then
    echo 'ci-packages: missing restore prerequisites; falling back to cold tool builds'
    return 0
  fi
  if ! parse_ci_packages_pin "$PIN_FILE"; then
    echo "ci-packages: $PIN_FILE is non-regular or malformed; falling back to cold tool builds"
    return 0
  fi

  ensure_scratch
  local parent_scratch="$scratch_dir"
  local reg_sub="$parent_scratch/sub-regula"
  local li_sub="$parent_scratch/sub-lean-intent"
  local reg_stage="$parent_scratch/stage-regula"
  local li_stage="$parent_scratch/stage-lean-intent"
  local reg_log="$parent_scratch/regula.log"
  local li_log="$parent_scratch/lean-intent.log"
  mkdir -p "$reg_sub" "$li_sub"

  local reg_pid='' li_pid='' reg_rc=0 li_rc=0
  ( run_in_subscratch "$reg_sub" fetch_and_stage_tool_build "$PKG_REGULA_BUILD" 'regula' "$REGULA_SOURCE_REPO" \
      "$PIN_REGULA_BUILD_VERSION" "$PIN_REGULA_BUILD_REV" "$PIN_REGULA_BUILD_DIGEST" "$reg_stage" ) > "$reg_log" 2>&1 &
  reg_pid=$!

  ( run_in_subscratch "$li_sub" fetch_and_stage_tool_build "$PKG_LEAN_INTENT_BUILD" 'lean-intent' "$LEAN_INTENT_SOURCE_REPO" \
      "$PIN_LEAN_INTENT_BUILD_VERSION" "$PIN_LEAN_INTENT_BUILD_REV" "$PIN_LEAN_INTENT_BUILD_DIGEST" "$li_stage" ) > "$li_log" 2>&1 &
  li_pid=$!

  wait "$reg_pid" || reg_rc=$?
  wait "$li_pid" || li_rc=$?
  [[ -s "$reg_log" ]] && cat "$reg_log"
  [[ -s "$li_log" ]] && cat "$li_log"

  if [[ "$reg_rc" == 0 ]] && install_staged_tool_build 'regula' "$reg_stage"; then
    echo "ci-packages: restored ${PKG_REGULA_BUILD}:${PIN_REGULA_BUILD_VERSION}@${PIN_REGULA_BUILD_DIGEST}"
  else
    echo "ci-packages: skipped ${PKG_REGULA_BUILD} restore; cold build will supply regula"
  fi

  if [[ "$li_rc" == 0 ]] && install_staged_tool_build 'lean-intent' "$li_stage"; then
    echo "ci-packages: restored ${PKG_LEAN_INTENT_BUILD}:${PIN_LEAN_INTENT_BUILD_VERSION}@${PIN_LEAN_INTENT_BUILD_DIGEST}"
  else
    echo "ci-packages: skipped ${PKG_LEAN_INTENT_BUILD} restore; cold build will supply lean-intent"
  fi
}

run_in_subscratch() {
  local scratch_dir="$1"
  shift
  trap - EXIT INT TERM
  "$@"
}

cmd_restore_ci_deps() {
  if (( $# != 0 && $# != 2 )); then
    usage
    exit 2
  fi
  local role='all'
  if (( $# == 2 )); then
    if [[ "$1" != '--role' ]]; then
      usage
      exit 2
    fi
    role="$2"
  fi

  local want_regula=0 want_lean_intent=0
  case "$role" in
    all|build|regula)
      want_regula=1
      want_lean_intent=1 ;;
    checks|no-comments)
      want_regula=0
      want_lean_intent=0 ;;
    *)
      echo "ci-packages: unsupported restore-ci-deps role: $role" >&2
      usage
      exit 2 ;;
  esac

  if [[ "$(uname -s)-$(uname -m)" != 'Linux-x86_64' ]]; then
    echo "ci-packages: skipping Linux-x86_64 restore-ci-deps (role=${role}) on $(uname -s)-$(uname -m)"
    return 0
  fi
  if [[ "${ACORN_DISABLE_GHCR_RESTORE:-0}" == '1' ]]; then
    echo "ci-packages: GHCR restore disabled (ACORN_DISABLE_GHCR_RESTORE=1, role=${role}); falling back to cold provision"
    return 0
  fi
  if [[ ! -e "$PIN_FILE" ]]; then
    echo "ci-packages: $PIN_FILE not present; falling back to cold provision"
    return 0
  fi
  if ! require_tools git awk sort openssl curl jq tar zstd find tee head od; then
    echo 'ci-packages: missing restore prerequisites; falling back to cold provision'
    return 0
  fi
  if ! parse_ci_packages_pin "$PIN_FILE"; then
    echo "ci-packages: $PIN_FILE is non-regular or malformed; falling back to cold provision"
    return 0
  fi

  ensure_scratch
  local t0="$SECONDS"
  local parent_scratch="$scratch_dir"
  local mat_sub="$parent_scratch/sub-mat"
  local cone_sub="$parent_scratch/sub-cone"
  local reg_sub="$parent_scratch/sub-regula"
  local li_sub="$parent_scratch/sub-lean-intent"
  local cone_stage="$parent_scratch/stage-mathlib"
  local reg_stage="$parent_scratch/stage-regula"
  local li_stage="$parent_scratch/stage-lean-intent"
  local cone_tag_file="$parent_scratch/mathlib.tag"
  local cone_dig_file="$parent_scratch/mathlib.digest"
  local cone_meta_file="$parent_scratch/mathlib.meta"
  local mat_log="$parent_scratch/mat.log"
  local cone_log="$parent_scratch/cone.log"
  local reg_log="$parent_scratch/regula.log"
  local li_log="$parent_scratch/lean-intent.log"
  mkdir -p "$mat_sub" "$cone_sub"

  local mat_pid='' cone_pid='' reg_pid='' li_pid=''
  local mat_rc=0 cone_rc=0 reg_rc=0 li_rc=0

  ( run_in_subscratch "$mat_sub" cmd_materialize_deps ) > "$mat_log" 2>&1 &
  mat_pid=$!

  ( run_in_subscratch "$cone_sub" fetch_and_stage_mathlib_cone "$cone_stage" "$cone_tag_file" "$cone_dig_file" "$cone_meta_file" ) > "$cone_log" 2>&1 &
  cone_pid=$!

  if [[ "$want_regula" == 1 ]]; then
    mkdir -p "$reg_sub"
    ( run_in_subscratch "$reg_sub" fetch_and_stage_tool_build "$PKG_REGULA_BUILD" 'regula' "$REGULA_SOURCE_REPO" \
        "$PIN_REGULA_BUILD_VERSION" "$PIN_REGULA_BUILD_REV" "$PIN_REGULA_BUILD_DIGEST" "$reg_stage" ) > "$reg_log" 2>&1 &
    reg_pid=$!
  fi

  if [[ "$want_lean_intent" == 1 ]]; then
    mkdir -p "$li_sub"
    ( run_in_subscratch "$li_sub" fetch_and_stage_tool_build "$PKG_LEAN_INTENT_BUILD" 'lean-intent' "$LEAN_INTENT_SOURCE_REPO" \
        "$PIN_LEAN_INTENT_BUILD_VERSION" "$PIN_LEAN_INTENT_BUILD_REV" "$PIN_LEAN_INTENT_BUILD_DIGEST" "$li_stage" ) > "$li_log" 2>&1 &
    li_pid=$!
  fi

  wait "$mat_pid" || mat_rc=$?
  wait "$cone_pid" || cone_rc=$?
  if [[ -n "$reg_pid" ]]; then
    wait "$reg_pid" || reg_rc=$?
  fi
  if [[ -n "$li_pid" ]]; then
    wait "$li_pid" || li_rc=$?
  fi

  [[ -s "$mat_log" ]] && cat "$mat_log"
  [[ -s "$cone_log" ]] && cat "$cone_log"
  [[ -s "$reg_log" ]] && cat "$reg_log"
  [[ -s "$li_log" ]] && cat "$li_log"

  if [[ "$mat_rc" != 0 ]]; then
    echo "ci-packages: materialize-deps failed (exit ${mat_rc}); skipping GHCR overlays so cold provision takes over ($((SECONDS - t0))s)"
    return 0
  fi

  local cone_status='skipped' reg_status='skipped' li_status='skipped'
  local cur_tag='' resolved_digest='' restored_pkgs=0

  if [[ "$cone_rc" == 0 ]]; then
    IFS= read -r cur_tag < "$cone_tag_file" || true
    IFS= read -r resolved_digest < "$cone_dig_file" || true
    if install_staged_mathlib_cone "$cone_stage" restored_pkgs; then
      if write_mathlib_cone_stamp "$cone_meta_file"; then
        cone_status="restored (${restored_pkgs} pkgs, ${cur_tag})"
        echo "ci-packages: restored ${PKG_MATHLIB_CONE}@${resolved_digest} (${restored_pkgs} packages for ${cur_tag})"
      else
        cone_status='stamp-failed'
      fi
    else
      cone_status='install-failed'
    fi
  fi

  if [[ "$want_regula" == 0 ]]; then
    reg_status="skipped (role=${role})"
  elif [[ "$reg_rc" == 0 ]]; then
    if install_staged_tool_build 'regula' "$reg_stage"; then
      reg_status="restored (${PIN_REGULA_BUILD_VERSION})"
      echo "ci-packages: restored ${PKG_REGULA_BUILD}:${PIN_REGULA_BUILD_VERSION}@${PIN_REGULA_BUILD_DIGEST}"
    else
      reg_status='install-failed'
    fi
  fi

  if [[ "$want_lean_intent" == 0 ]]; then
    li_status="skipped (role=${role})"
  elif [[ "$li_rc" == 0 ]]; then
    if install_staged_tool_build 'lean-intent' "$li_stage"; then
      li_status="restored (${PIN_LEAN_INTENT_BUILD_VERSION})"
      echo "ci-packages: restored ${PKG_LEAN_INTENT_BUILD}:${PIN_LEAN_INTENT_BUILD_VERSION}@${PIN_LEAN_INTENT_BUILD_DIGEST}"
    else
      li_status='install-failed'
    fi
  fi

  echo "ci-packages: restore-ci-deps finished in $((SECONDS - t0))s (role=${role}, mathlib-cone=${cone_status}, regula-build=${reg_status}, lean-intent-build=${li_status})"
}

# Verify Sigstore SLSA Provenance v1 attestation for acorn-main-base against the
# exact downloaded manifest bytes (whose local SHA-256 equals manifest_digest).
verify_main_base_attestation() {
  local manifest_file="$1" manifest_digest="$2" base_sha="$3"
  local manifest_hex="${manifest_digest#sha256:}"
  local att_json="$scratch_dir/attestation.main-base.json"
  local gh_cache="$scratch_dir/gh-cache.main-base"
  local gh_state="$scratch_dir/gh-state.main-base"

  if ! command -v gh >/dev/null 2>&1; then
    echo 'ci-packages: gh CLI unavailable for Sigstore attestation verification' >&2
    return 1
  fi
  mkdir -p "$gh_cache" "$gh_state"
  if ! XDG_CACHE_HOME="$gh_cache" XDG_STATE_HOME="$gh_state" \
    gh attestation verify "$manifest_file" \
    --repo "$GHCR_SOURCE_REPO" \
    --signer-workflow "$SIGNER_WORKFLOW" \
    --source-ref "$SIGNER_REF" \
    --source-digest "$base_sha" \
    --deny-self-hosted-runners \
    --predicate-type 'https://slsa.dev/provenance/v1' \
    --format json > "$att_json"; then
    return 1
  fi

  jq -e \
    --arg subj_name "ghcr.io/${GHCR_OWNER}/${PKG_MAIN_BASE}" \
    --arg manifest_hex "$manifest_hex" \
    --arg base_sha "$base_sha" \
    --arg source_ref "$SIGNER_REF" '
      type == "array" and length > 0 and any(.[];
        ((.verificationResult.statement.subject // []) |
          any(.[]; .name == $subj_name and .digest.sha256 == $manifest_hex)) and
        ((.verificationResult.statement.predicate.buildDefinition.resolvedDependencies // []) |
          any(.[]; .digest.gitCommit == $base_sha)) and
        (.verificationResult.signature.certificate.sourceRepositoryRef == $source_ref) and
        (.verificationResult.signature.certificate.sourceRepositoryDigest == $base_sha)
      )
    ' "$att_json" >/dev/null
}

# Filter regular files under <root_dir> into two NUL-separated lists using one
# POSIX awk pass: files whose owning Lean module is in <exclude_mods_file>, and
# files outside <exclude_mods_file>.
partition_build_files_by_module() {
  local root_dir="$1" exclude_mods="$2" out_excluded="$3" out_kept="$4"
  : > "$out_excluded"
  : > "$out_kept"
  [[ -d "$root_dir" && ! -L "$root_dir" ]] || return 0

  local prefix="${root_dir%/}/"
  local all_files="$scratch_dir/part.all"
  find "$root_dir" -type f -print > "$all_files" || return 1

  awk -v excl_path="$exclude_mods" -v pfx="$prefix" \
      -v out_ex="$out_excluded" -v out_kp="$out_kept" '
    BEGIN {
      while ((getline m < excl_path) > 0) {
        if (m != "") excl[m] = 1
      }
      close(excl_path)
      pfx_len = length(pfx)
    }
    {
      path = $0
      if (substr(path, 1, pfx_len) != pfx) next
      rel = substr(path, pfx_len + 1)
      # Split into dir and basename
      last_slash = 0
      for (i = length(rel); i >= 1; i--) {
        if (substr(rel, i, 1) == "/") {
          last_slash = i
          break
        }
      }
      if (last_slash > 0) {
        dir = substr(rel, 1, last_slash - 1)
        base = substr(rel, last_slash + 1)
      } else {
        dir = ""
        base = rel
      }
      dot = index(base, ".")
      leaf = (dot > 1) ? substr(base, 1, dot - 1) : base
      if (dir != "") {
        gsub(/\//, ".", dir)
        mod = dir "." leaf
      } else {
        mod = leaf
      }
      if (mod in excl) {
        printf "%s%c", path, 0 > out_ex
      } else {
        printf "%s%c", path, 0 > out_kp
      }
    }
    END {
      close(out_ex)
      close(out_kp)
    }
  ' "$all_files"
}

strip_package_lakefile_olean() {
  local pkg="$1" lake_dir config_dir sub sub_name f
  is_allowed_local_package "$pkg" || return 1
  check_workspace_dir_containment "packages/${pkg}" require-present || return 1
  lake_dir="packages/${pkg}/.lake"
  if [[ -L "$lake_dir" ]]; then
    echo "ci-packages: refusing symlinked .lake directory: ${lake_dir}" >&2
    return 1
  fi
  [[ -d "$lake_dir" ]] || return 0
  check_workspace_dir_containment "$lake_dir" require-present || return 1
  for f in "${lake_dir}/lakefile.olean" "${lake_dir}/lakefile.olean.trace" "${lake_dir}/lakefile.olean.lock"; do
    if [[ -L "$f" ]] || { [[ -e "$f" ]] && [[ ! -f "$f" ]]; }; then
      echo "ci-packages: refusing non-regular Lake config cache entry: ${f}" >&2
      return 1
    fi
    if [[ -f "$f" ]]; then
      rm -f -- "$f"
    fi
  done
  config_dir="${lake_dir}/config"
  if [[ -L "$config_dir" ]]; then
    echo "ci-packages: refusing symlinked Lake config cache directory: ${config_dir}" >&2
    return 1
  fi
  if [[ -d "$config_dir" ]]; then
    check_workspace_dir_containment "$config_dir" require-present || return 1
    while IFS= read -r -d '' sub; do
      sub_name="${sub##*/}"
      [[ "$sub_name" =~ ^[0-9]+$ ]] || continue
      if [[ -L "$sub" || ! -d "$sub" ]]; then
        echo "ci-packages: refusing non-directory Lake config cache subdir: ${sub}" >&2
        return 1
      fi
      check_workspace_dir_containment "${config_dir}/${sub_name}" require-present || return 1
      for f in "${sub}/lakefile.olean" "${sub}/lakefile.olean.trace" "${sub}/lakefile.olean.lock"; do
        if [[ -L "$f" ]] || { [[ -e "$f" ]] && [[ ! -f "$f" ]]; }; then
          echo "ci-packages: refusing non-regular Lake config cache entry: ${f}" >&2
          return 1
        fi
        if [[ -f "$f" ]]; then
          rm -f -- "$f"
        fi
      done
    done < <(
      shopt -s nullglob
      for sub in "${config_dir}"/*; do
        printf '%s\0' "$sub"
      done
    )
  fi
}

strip_native_provenance_files() {
  rm -f -- \
    lean/.lake/build/native-provenance.txt \
    lean/.lake/build/native-provenance.txt.hash \
    lean/.lake/build/native-provenance.txt.trace \
    lean/.lake/build/native-build-identity.txt \
    lean/.lake/build/native-build-identity.txt.hash \
    lean/.lake/build/native-build-identity.txt.trace \
    lean/.lake/build/native-source-inventory.txt \
    lean/.lake/build/native-source-inventory.txt.hash \
    lean/.lake/build/native-source-inventory.txt.trace
}

cmd_restore_main_base() {
  if (( $# > 1 )); then
    usage
    exit 2
  fi
  if [[ "$(uname -s)-$(uname -m)" != 'Linux-x86_64' ]]; then
    echo "ci-packages: skipping Linux-x86_64 ${PKG_MAIN_BASE} restore on $(uname -s)-$(uname -m)"
    return 0
  fi
  if [[ "${ACORN_DISABLE_GHCR_RESTORE:-0}" == '1' ]]; then
    echo "ci-packages: GHCR restore disabled (ACORN_DISABLE_GHCR_RESTORE=1); skipping ${PKG_MAIN_BASE}"
    return 0
  fi
  local base_ref="${1:-origin/main}"
  if ! require_tools git awk sort openssl curl jq tar zstd gh tee; then
    echo 'ci-packages: missing restore prerequisites; falling back to cold build'
    return 0
  fi

  local base_sha=''
  if ! base_sha=$(git --no-optional-locks merge-base "$base_ref" HEAD 2>/dev/null) ||
      [[ ! "$base_sha" =~ ^[0-9a-f]{40}$ ]]; then
    echo "ci-packages: unable to resolve merge-base with ${base_ref}; falling back to cold build"
    return 0
  fi

  ensure_scratch
  local dirty_file="$scratch_dir/main-base.dirty"
  local globs_pkgs_file="$scratch_dir/main-base.globs-pkgs"
  local auth_cfg="$scratch_dir/auth.main-base.cfg"
  local manifest_digest='' manifest_file="$scratch_dir/manifest.main-base.json"
  local blob_file="$scratch_dir/main-base.tar.zst"
  local stage_dir="$scratch_dir/stage-main-base"
  local layer_digest='' layer_size='' head_rc=0 first_line=''

  local -a candidate_shas=()
  local cand_sha='' selected_base_sha=''
  while IFS= read -r cand_sha; do
    [[ "$cand_sha" =~ ^[0-9a-f]{40}$ ]] || continue
    candidate_shas+=("$cand_sha")
  done < <(git --no-optional-locks rev-list --first-parent --max-count="$MAIN_BASE_MAX_ANCESTORS" "$base_sha" 2>/dev/null || true)
  if (( ${#candidate_shas[@]} == 0 )); then
    candidate_shas=("$base_sha")
  fi

  if ! ghcr_fetch_auth_config "$PKG_MAIN_BASE" pull "$auth_cfg"; then
    echo 'ci-packages: failed to obtain read-only GHCR pull token for acorn-main-base; falling back to cold build'
    return 0
  fi

  for cand_sha in "${candidate_shas[@]}"; do
    if ! compute_dirty_cone_internal "$cand_sha" "$globs_pkgs_file" > "$dirty_file"; then
      echo "ci-packages: dirty-cone computation failed for base ${cand_sha}; falling back to cold build"
      return 0
    fi

    first_line=''
    IFS= read -r first_line < "$dirty_file" || true
    if [[ "$first_line" == 'DIRTY=ALL' ]]; then
      echo "ci-packages: dirty cone is ALL (at base ${cand_sha}); skipping acorn-main-base restore (cold build)"
      return 0
    fi

    manifest_digest=''
    layer_digest=''
    layer_size=''
    head_rc=0
    ghcr_head_manifest "$PKG_MAIN_BASE" "sha-${cand_sha}" "$auth_cfg" manifest_digest || head_rc=$?
    if [[ "$head_rc" == 3 ]]; then
      echo "ci-packages: acorn-main-base:sha-${cand_sha} not yet published in GHCR; checking earlier verified ancestor"
      continue
    elif [[ "$head_rc" != 0 || ! "$manifest_digest" =~ ^sha256:[0-9a-f]{64}$ ]]; then
      echo "ci-packages: failed to resolve immutable digest for acorn-main-base:sha-${cand_sha}; checking earlier verified ancestor"
      continue
    fi

    if ! ghcr_get_manifest_by_digest "$PKG_MAIN_BASE" "$manifest_digest" "$auth_cfg" "$manifest_file"; then
      echo "ci-packages: failed to fetch verified manifest acorn-main-base@${manifest_digest}; checking earlier verified ancestor"
      continue
    fi
    if ! verify_main_base_attestation "$manifest_file" "$manifest_digest" "$cand_sha"; then
      echo "ci-packages: Sigstore provenance verification failed for acorn-main-base@${manifest_digest} (expected commit ${cand_sha}); checking earlier verified ancestor"
      continue
    fi
    if ! parse_single_layer_manifest "$manifest_file" "$PKG_MAIN_BASE" "sha-${cand_sha}" "$cand_sha" layer_digest layer_size; then
      echo "ci-packages: invalid or mismatched acorn-main-base manifest (expected sha-${cand_sha}); checking earlier verified ancestor"
      continue
    fi
    selected_base_sha="$cand_sha"
    break
  done

  if [[ -z "$selected_base_sha" ]]; then
    echo "ci-packages: no Sigstore-attested acorn-main-base found within ${#candidate_shas[@]} first-parent ancestor(s) of ${base_sha}; falling back to cold build"
    return 0
  fi
  base_sha="$selected_base_sha"

  # Always exclude dirty_cone(base_sha..HEAD) AND NativeApp.Build's reverse-import
  # closure because NativeApp.Build embeds native-provenance.txt /
  # native-build-identity.txt / native-source-inventory.txt at compile time via
  # include_str.
  local mod_list="$scratch_dir/main-base.mods"
  local prov_closure="$scratch_dir/main-base.prov.closure"
  local exclude_mods="$scratch_dir/main-base.exclude"

  if ! compute_provenance_exclusion_closure_internal "$prov_closure" "$mod_list"; then
    echo 'ci-packages: failed to compute provenance exclusion closure; falling back to cold build'
    return 0
  fi
  {
    if [[ "$first_line" != 'DIRTY=NONE' ]]; then
      cat "$dirty_file"
    fi
    cat "$prov_closure"
  } | awk 'NF > 0' | LC_ALL=C sort -u > "$exclude_mods"

  if ! ghcr_get_blob_by_digest "$PKG_MAIN_BASE" "$layer_digest" "$layer_size" "$auth_cfg" "$blob_file"; then
    echo "ci-packages: failed to fetch verified blob ${layer_digest}; falling back to cold build"
    return 0
  fi
  if ! audit_tar_zst main-base "$blob_file"; then
    echo 'ci-packages: acorn-main-base archive failed safety audit; falling back to cold build'
    return 0
  fi

  mkdir -p "$stage_dir"
  if ! zstd -dc -- "$blob_file" | tar --no-same-owner -xf - -C "$stage_dir"; then
    echo 'ci-packages: failed to unpack acorn-main-base into staging dir; falling back to cold build'
    return 0
  fi
  if ! verify_staged_tree_regular_only "$stage_dir"; then
    echo 'ci-packages: staged acorn-main-base failed regular-file audit; falling back to cold build'
    return 0
  fi

  # Compute a UTC timestamp strictly older than every checked-out excluded source
  # file (dirty_cone(base_sha..HEAD) plus NativeApp.Build's reverse-import closure) and any
  # globs-only edited packages/<pkg>/lakefile.toml manifest (falling back to all
  # tracked Lean sources if none exist on disk) so Lake cold-compiles 100% of
  # excluded modules and re-evaluates changed manifests.
  local min_epoch='' src_epoch='' src_path target_epoch='' touch_stamp=''
  local exclude_paths="$scratch_dir/main-base.exclude.paths"
  awk -F '\t' '
    NR == FNR { ex[$1] = 1; next }
    ($1 in ex) { print $2 }
  ' "$exclude_mods" "$mod_list" > "$exclude_paths"
  while IFS= read -r src_path; do
    [[ -n "$src_path" ]] || continue
    if [[ -f "$src_path" && ! -L "$src_path" ]]; then
      if src_epoch=$(file_mtime_epoch "$src_path"); then
        if [[ -z "$min_epoch" || "$src_epoch" -lt "$min_epoch" ]]; then
          min_epoch="$src_epoch"
        fi
      fi
    fi
  done < "$exclude_paths"

  local globs_pkg=''
  if [[ -s "$globs_pkgs_file" ]]; then
    while IFS= read -r globs_pkg; do
      [[ -n "$globs_pkg" ]] || continue
      src_path="packages/${globs_pkg}/lakefile.toml"
      if [[ -f "$src_path" && ! -L "$src_path" ]]; then
        if src_epoch=$(file_mtime_epoch "$src_path"); then
          if [[ -z "$min_epoch" || "$src_epoch" -lt "$min_epoch" ]]; then
            min_epoch="$src_epoch"
          fi
        fi
      fi
    done < "$globs_pkgs_file"
  fi

  if [[ -z "$min_epoch" ]]; then
    while IFS=$'\t' read -r _ src_path; do
      if [[ -f "$src_path" && ! -L "$src_path" ]]; then
        if src_epoch=$(file_mtime_epoch "$src_path"); then
          if [[ -z "$min_epoch" || "$src_epoch" -lt "$min_epoch" ]]; then
            min_epoch="$src_epoch"
          fi
        fi
      fi
    done < "$mod_list"
  fi
  if [[ -z "$min_epoch" ]]; then
    min_epoch=$(date +%s)
  fi
  target_epoch=$((min_epoch - 60))
  if (( target_epoch < 1 )); then
    target_epoch=1
  fi
  if ! touch_stamp=$(format_utc_touch_stamp "$target_epoch"); then
    echo 'ci-packages: failed to format UTC touch timestamp; falling back to cold build'
    return 0
  fi

  local -a build_roots=('lean/.lake/build')
  local pkg_list_file="$scratch_dir/main-base.local-pkgs"
  local pkg build_root existing_symlink=''
  if ! list_present_local_packages > "$pkg_list_file"; then
    echo 'ci-packages: local workspace package inspection failed; falling back to cold build'
    return 0
  fi
  while IFS= read -r pkg; do
    [[ -n "$pkg" ]] || continue
    build_roots+=("packages/${pkg}/.lake/build")
  done < "$pkg_list_file"

  for build_root in "${build_roots[@]}"; do
    if ! ensure_workspace_dir "$build_root"; then
      echo "ci-packages: workspace ${build_root} failed containment check; falling back to cold build"
      return 0
    fi
    existing_symlink=''
    if ! existing_symlink=$(find "$build_root" -type l -print | head -n 1) || [[ -n "$existing_symlink" ]]; then
      echo "ci-packages: refusing existing symlink or unreadable entry inside ${build_root}; falling back to cold build"
      return 0
    fi
  done

  # Unconditionally strip provenance outputs, any Lake config cache for packages
  # with globs-only lakefile.toml edits, and any pre-existing artifacts for
  # excluded modules before installing verified clean files into build roots.
  strip_native_provenance_files
  if [[ -s "$globs_pkgs_file" ]]; then
    while IFS= read -r globs_pkg; do
      [[ -n "$globs_pkg" ]] || continue
      if ! strip_package_lakefile_olean "$globs_pkg"; then
        echo "ci-packages: failed to clear Lake config cache for packages/${globs_pkg}; falling back to cold build"
        return 0
      fi
    done < "$globs_pkgs_file"
  fi
  local sub ex_list="$scratch_dir/ex.nul" kp_list="$scratch_dir/kp.nul"
  for build_root in "${build_roots[@]}"; do
    for sub in lib/lean ir; do
      if [[ -d "${build_root}/${sub}" && ! -L "${build_root}/${sub}" ]]; then
        partition_build_files_by_module "${build_root}/${sub}" "$exclude_mods" "$ex_list" "$kp_list"
        if [[ -s "$ex_list" ]]; then
          xargs -0 rm -f -- < "$ex_list"
        fi
      fi
    done
  done

  # Filter staged tree in one awk pass per subtree, backdate all clean files
  # strictly older than dirty sources, validate unique destination directories,
  # and install strictly non-dirty files into build roots.
  local staged_root staged_file rel_dest dst_dir
  local restored_files=0 skipped_files=0 excluded_count=0
  local dirs_file="$scratch_dir/dest.dirs"
  excluded_count=$(wc -l < "$exclude_mods" | awk '{print $1}')

  for build_root in "${build_roots[@]}"; do
    for sub in lib/lean ir; do
      staged_root="${stage_dir}/${build_root}/${sub}"
      if [[ ! -d "$staged_root" ]]; then
        continue
      fi
      partition_build_files_by_module "$staged_root" "$exclude_mods" "$ex_list" "$kp_list"
      if [[ -s "$ex_list" ]]; then
        skipped_files=$((skipped_files + $(tr -cd '\000' < "$ex_list" | wc -c | awk '{print $1}')))
        xargs -0 rm -f -- < "$ex_list"
      fi
      if [[ ! -s "$kp_list" ]]; then
        continue
      fi
      xargs -0 env TZ=UTC touch -t "$touch_stamp" -- < "$kp_list"

      tr '\000' '\n' < "$kp_list" | awk -v pfx="${stage_dir}/" '
        {
          rel = substr($0, length(pfx) + 1)
          sub(/\/[^\/]+$/, "", rel)
          print rel
        }
      ' | LC_ALL=C sort -u > "$dirs_file"

      while IFS= read -r dst_dir; do
        [[ -n "$dst_dir" ]] || continue
        if ! ensure_workspace_dir "$dst_dir"; then
          echo "ci-packages: destination containment check failed for $dst_dir; aborting restore"
          return 0
        fi
      done < "$dirs_file"

      while IFS= read -r -d '' staged_file; do
        rel_dest="${staged_file#"${stage_dir}/"}"
        mv -f -- "$staged_file" "$rel_dest"
        restored_files=$((restored_files + 1))
      done < "$kp_list"
    done
  done

  # Final belt-and-suspenders strip after restore.
  strip_native_provenance_files
  if [[ -s "$globs_pkgs_file" ]]; then
    while IFS= read -r globs_pkg; do
      [[ -n "$globs_pkg" ]] || continue
      strip_package_lakefile_olean "$globs_pkg" || true
    done < "$globs_pkgs_file"
  fi
  echo "ci-packages: restored ${PKG_MAIN_BASE}@${manifest_digest} for base ${base_sha} (restored ${restored_files} files, excluded ${excluded_count} modules / ${skipped_files} staged files, mtime UTC ${touch_stamp})"
}

cmd_check_tag() {
  if (( $# != 2 )); then
    usage
    exit 2
  fi
  require_tools curl jq awk || exit 1
  local pkg="$1" tag="$2"
  validate_package_tag "$pkg" "$tag" || exit 2
  ensure_scratch
  local auth_cfg="$scratch_dir/auth.check.cfg"
  local digest='' rc=0
  ghcr_fetch_auth_config "$pkg" pull-auth "$auth_cfg" || rc=$?
  if [[ "$rc" != 0 ]]; then
    return "$rc"
  fi
  ghcr_head_manifest "$pkg" "$tag" "$auth_cfg" digest || rc=$?
  if [[ "$rc" == 0 ]]; then
    printf '%s\n' "$digest"
    return 0
  fi
  return "$rc"
}

# Verify GHCR tag existence AND Sigstore SLSA Provenance v1 + OCI single-layer
# manifest validity fail-closed.
# Exit codes:
#   0: tag exists and passes full Sigstore provenance + manifest verification (prints digest)
#   3: tag or package does not exist in GHCR
#   4: tag exists in GHCR but failed Sigstore provenance or manifest verification
#   1: transport, tool, or registry error
#   2: invalid usage/arguments
cmd_verify_tag() {
  if (( $# < 2 || $# > 3 )); then
    usage
    exit 2
  fi
  require_tools curl jq awk openssl gh || exit 1
  local pkg="$1" tag="$2" expected_rev="${3:-}"
  validate_package_tag "$pkg" "$tag" || exit 2
  if [[ "$pkg" == "$PKG_MAIN_BASE" ]]; then
    if [[ -z "$expected_rev" || ! "$expected_rev" =~ ^[0-9a-f]{40}$ || "$tag" != "sha-${expected_rev}" ]]; then
      echo "ci-packages: verify-tag for ${pkg} requires 40-hex expected_rev matching ${tag}" >&2
      exit 2
    fi
  elif [[ -n "$expected_rev" && ! "$expected_rev" =~ ^[0-9a-f]{40}$ ]]; then
    echo "ci-packages: invalid expected_rev for verify-tag: ${expected_rev}" >&2
    exit 2
  fi

  ensure_scratch
  local auth_cfg="$scratch_dir/auth.verify-tag.cfg"
  local manifest_file="$scratch_dir/manifest.verify-tag.json"
  local digest='' rc=0 layer_digest='' layer_size='' attested_rev=''

  ghcr_fetch_auth_config "$pkg" pull-auth "$auth_cfg" || rc=$?
  if [[ "$rc" != 0 ]]; then
    return "$rc"
  fi
  ghcr_head_manifest "$pkg" "$tag" "$auth_cfg" digest || rc=$?
  if [[ "$rc" != 0 ]]; then
    return "$rc"
  fi
  if [[ ! "$digest" =~ ^sha256:[0-9a-f]{64}$ ]]; then
    echo "ci-packages: invalid manifest digest returned for ${pkg}:${tag}: ${digest}" >&2
    return 1
  fi
  if ! ghcr_get_manifest_by_digest "$pkg" "$digest" "$auth_cfg" "$manifest_file"; then
    echo "ci-packages: failed to fetch verified manifest ${pkg}@${digest}" >&2
    return 1
  fi

  if [[ "$pkg" == "$PKG_MAIN_BASE" ]]; then
    if ! verify_main_base_attestation "$manifest_file" "$digest" "$expected_rev"; then
      echo "ci-packages: ${pkg}:${tag} (${digest}) failed Sigstore SLSA Provenance v1 verification for ${expected_rev}" >&2
      return 4
    fi
    if ! parse_single_layer_manifest "$manifest_file" "$PKG_MAIN_BASE" "$tag" "$expected_rev" layer_digest layer_size; then
      echo "ci-packages: ${pkg}:${tag} (${digest}) failed single-layer OCI manifest validation" >&2
      return 4
    fi
  else
    if ! verify_mathlib_cone_attestation "$manifest_file" "$digest" "$auth_cfg" attested_rev; then
      echo "ci-packages: ${pkg}:${tag} (${digest}) failed Sigstore SLSA Provenance v1 verification" >&2
      return 4
    fi
    if [[ -n "$expected_rev" && "$attested_rev" != "$expected_rev" ]]; then
      echo "ci-packages: ${pkg}:${tag} (${digest}) attested revision ${attested_rev} does not match expected ${expected_rev}" >&2
      return 4
    fi
    if ! parse_single_layer_manifest "$manifest_file" "$PKG_MATHLIB_CONE" "$tag" "$attested_rev" layer_digest layer_size; then
      echo "ci-packages: ${pkg}:${tag} (${digest}) failed single-layer OCI manifest validation" >&2
      return 4
    fi
  fi

  printf '%s\n' "$digest"
  return 0
}

cmd_pack_mathlib_cone() {
  if (( $# != 1 )); then
    usage
    exit 2
  fi
  require_tools git awk sort find tar zstd openssl jq tee head od || exit 1
  local out_archive="$1"
  check_workspace_dir_containment 'lean/.lake/packages/mathlib' require-present || exit 1
  if [[ ! -f 'lean/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean' ||
        -L 'lean/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean' ]]; then
    echo 'ci-packages: provisioned Mathlib.olean is required before packing acorn-mathlib-cone' >&2
    exit 1
  fi
  local expected_lean_ver='' pack_olean_ver=''
  read_pinned_lean_version expected_lean_ver || exit 1
  if ! read_olean_header_version 'lean/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean' pack_olean_ver ||
     [[ "$pack_olean_ver" != "$expected_lean_ver" ]]; then
    echo "ci-packages: provisioned Mathlib.olean compiler version (${pack_olean_ver:-invalid}) does not match lean/lean-toolchain (${expected_lean_ver}); refusing to pack stale cone" >&2
    exit 1
  fi

  ensure_scratch
  local tc_sha='' man_sha='' imp_sha='' cone_tag=''
  local direct_file="$scratch_dir/pack.direct"
  local mathlib_seeds="$scratch_dir/pack.mathlib.seeds"
  local mathlib_find="$scratch_dir/pack.mathlib.find.nul"
  local mathlib_mods="$scratch_dir/pack.mathlib.mods"
  local mathlib_edges="$scratch_dir/pack.mathlib.edges"
  local mathlib_cone="$scratch_dir/pack.mathlib.cone"
  local file_list="$scratch_dir/pack.mathlib.files"

  compute_mathlib_cone_metadata tc_sha man_sha imp_sha cone_tag "$direct_file" || exit 1
  awk '/^Mathlib\./ { print }' "$direct_file" > "$mathlib_seeds"
  if [[ ! -s "$mathlib_seeds" ]]; then
    echo 'ci-packages: expected at least one direct Mathlib.* import from Acorn' >&2
    exit 1
  fi

  if ! find lean/.lake/packages/mathlib/Mathlib -type f -name '*.lean' -print0 > "$mathlib_find"; then
    echo 'ci-packages: failed to enumerate Mathlib .lean sources' >&2
    exit 1
  fi

  local path rel mod
  : > "$mathlib_mods"
  while IFS= read -r -d '' path; do
    rel="${path#lean/.lake/packages/mathlib/}"
    rel="${rel%.lean}"
    mod="${rel//\//.}"
    printf '%s\t%s\n' "$mod" "$path" >> "$mathlib_mods"
  done < "$mathlib_find"
  if [[ ! -s "$mathlib_mods" ]]; then
    echo 'ci-packages: no Mathlib .lean sources discovered under lean/.lake/packages/mathlib/Mathlib' >&2
    exit 1
  fi

  extract_lean_imports "$mathlib_mods" "$mathlib_edges" || exit 1
  bfs_closure "$mathlib_edges" "$mathlib_seeds" forward "$mathlib_cone" || exit 1

  : > "$file_list"
  local mathlib_license='lean/.lake/packages/mathlib/LICENSE'
  if [[ ! -f "$mathlib_license" || -L "$mathlib_license" || ! -s "$mathlib_license" ]]; then
    echo "ci-packages: missing, empty, or non-regular required license file: $mathlib_license" >&2
    exit 1
  fi
  printf '%s\n' "$mathlib_license" >> "$file_list"
  find lean/.lake/packages/mathlib -maxdepth 1 -type f \
    \( -name 'NOTICE*' -o -name 'COPYING*' \) -print >> "$file_list" || exit 1

  for path in \
    lean/.lake/packages/mathlib/lakefile.lean \
    lean/.lake/packages/mathlib/lake-manifest.json \
    lean/.lake/packages/mathlib/lean-toolchain \
    lean/.lake/packages/mathlib/Mathlib.lean; do
    if [[ -f "$path" && ! -L "$path" ]]; then
      printf '%s\n' "$path" >> "$file_list"
    fi
  done

  # Root Mathlib.* build artifacts satisfy Bootstrap.lean's Mathlib.olean check
  # and Lake's Module.checkArtifactsExist (lib/lean + ir).
  local art
  for art in \
    lean/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.* \
    lean/.lake/packages/mathlib/.lake/build/ir/Mathlib.*; do
    if [[ -f "$art" && ! -L "$art" && "$art" != *.rsp ]]; then
      printf '%s\n' "$art" >> "$file_list"
    fi
  done

  local rel_mod src_lean mod_count=0
  while IFS= read -r mod; do
    [[ "$mod" == Mathlib.* ]] || continue
    rel_mod="${mod//.//}"
    src_lean="lean/.lake/packages/mathlib/${rel_mod}.lean"
    if [[ -f "$src_lean" && ! -L "$src_lean" ]]; then
      printf '%s\n' "$src_lean" >> "$file_list"
    fi
    for art in \
      "lean/.lake/packages/mathlib/.lake/build/lib/lean/${rel_mod}".* \
      "lean/.lake/packages/mathlib/.lake/build/ir/${rel_mod}".*; do
      if [[ -f "$art" && ! -L "$art" && "$art" != *.rsp ]]; then
        printf '%s\n' "$art" >> "$file_list"
      fi
    done
    mod_count=$((mod_count + 1))
  done < "$mathlib_cone"

  local pkg pkg_dir pkg_license
  local -a required_licenses=("$mathlib_license")
  for pkg in "${MATHLIB_EXTRA_PKGS[@]}"; do
    pkg_dir="lean/.lake/packages/$pkg"
    if [[ -L "$pkg_dir" ]]; then
      echo "ci-packages: refusing symlinked package directory: $pkg_dir" >&2
      exit 1
    fi
    if [[ -d "$pkg_dir" ]]; then
      pkg_license="$pkg_dir/LICENSE"
      if [[ ! -f "$pkg_license" || -L "$pkg_license" || ! -s "$pkg_license" ]]; then
        echo "ci-packages: missing, empty, or non-regular required license file for ${pkg}: ${pkg_license}" >&2
        exit 1
      fi
      find "$pkg_dir" \
        \( -path "$pkg_dir/.git" -o -path "$pkg_dir/.lake/build/bin" \) -prune \
        -o -type f ! -name '*.rsp' -print >> "$file_list" || exit 1
      required_licenses+=("$pkg_license")
    fi
  done

  LC_ALL=C sort -u -o "$file_list" "$file_list"
  if [[ ! -s "$file_list" ]]; then
    echo 'ci-packages: empty file list when packing acorn-mathlib-cone' >&2
    exit 1
  fi

  local req_license
  for req_license in "${required_licenses[@]}"; do
    if ! awk -v target="$req_license" '$0 == target { found = 1; exit } END { exit (found ? 0 : 1) }' "$file_list"; then
      echo "ci-packages: required license file absent from archive file list: $req_license" >&2
      exit 1
    fi
  done

  COPYFILE_DISABLE=1 tar -cf - -T "$file_list" | zstd -3 -T0 -q -f -o "$out_archive"
  audit_tar_zst mathlib-cone "$out_archive" || {
    rm -f -- "$out_archive"
    exit 1
  }
  echo "ci-packages: packed ${PKG_MATHLIB_CONE} (${cone_tag}, ${mod_count} transitive Mathlib modules, $(file_size_bytes "$out_archive") bytes)" >&2
}

cmd_pack_main_base() {
  if (( $# != 1 )); then
    usage
    exit 2
  fi
  require_tools find sort tar zstd openssl tee || exit 1
  local out_archive="$1" pkg
  local -a pack_dirs=('lean/.lake/build/lib/lean' 'lean/.lake/build/ir')
  check_workspace_dir_containment 'lean/.lake/build/lib/lean' require-present || exit 1
  check_workspace_dir_containment 'lean/.lake/build/ir' require-present || exit 1

  ensure_scratch
  local pkg_list_file="$scratch_dir/pack.main-base.local-pkgs"
  list_present_local_packages > "$pkg_list_file" || exit 1
  while IFS= read -r pkg; do
    [[ -n "$pkg" ]] || continue
    check_workspace_dir_containment "packages/${pkg}/.lake/build/lib/lean" require-present || exit 1
    check_workspace_dir_containment "packages/${pkg}/.lake/build/ir" require-present || exit 1
    pack_dirs+=("packages/${pkg}/.lake/build/lib/lean" "packages/${pkg}/.lake/build/ir")
  done < "$pkg_list_file"

  local file_list="$scratch_dir/pack.main-base.files"
  find "${pack_dirs[@]}" \
    -type f ! -name '*.rsp' \
    ! -name 'native-provenance*' \
    ! -name 'native-build-identity*' \
    ! -name 'native-source-inventory*' \
    -print | LC_ALL=C sort -u > "$file_list"
  if [[ ! -s "$file_list" ]]; then
    echo 'ci-packages: build/{lib/lean,ir} has no regular files to pack' >&2
    exit 1
  fi

  COPYFILE_DISABLE=1 tar -cf - -T "$file_list" | zstd -3 -T0 -q -f -o "$out_archive"
  audit_tar_zst main-base "$out_archive" || {
    rm -f -- "$out_archive"
    exit 1
  }
  echo "ci-packages: packed ${PKG_MAIN_BASE} ($(wc -l < "$file_list" | awk '{print $1}') files, $(file_size_bytes "$out_archive") bytes)" >&2
}

normalize_ghcr_location() {
  local raw="$1" url=''
  raw="${raw%$'\r'}"
  if [[ "$raw" == /* ]]; then
    url="https://ghcr.io${raw}"
  else
    url="$raw"
  fi
  if [[ "$url" != https://ghcr.io/* ]]; then
    echo "ci-packages: refusing non-GHCR upload Location: $url" >&2
    return 1
  fi
  printf '%s\n' "$url"
}

extract_http_header() {
  local hdr_file="$1" target_name="$2"
  [[ -f "$hdr_file" && ! -L "$hdr_file" ]] || return 0
  awk -v name="$target_name" '
    {
      line = $0
      sub(/\r$/, "", line)
      if (line ~ /^HTTP\//) {
        val = ""
        next
      }
      colon = index(line, ":")
      if (colon > 1) {
        k = tolower(substr(line, 1, colon - 1))
        if (k == name) {
          v = substr(line, colon + 1)
          sub(/^[ \t]+/, "", v)
          sub(/[ \t]+$/, "", v)
          val = v
        }
      }
    }
    END {
      if (val != "") print val
    }
  ' "$hdr_file"
}

ghcr_log_http_error() {
  local context="$1" http_code="$2" body_file="$3" snippet=''
  if [[ -f "$body_file" && ! -L "$body_file" && -s "$body_file" ]]; then
    snippet=$(
      {
        head -c 512 "$body_file" 2>/dev/null |
          LC_ALL=C tr '\r\n\t' '   ' |
          LC_ALL=C tr -cd '\040-\176'
        printf '\n'
      } | awk '
        {
          gsub(/ +/, " ")
          sub(/^ /, "")
          sub(/ $/, "")
          gsub(/[Aa][Uu][Tt][Hh][Oo][Rr][Ii][Zz][Aa][Tt][Ii][Oo][Nn]:[ ]*[^ ",;}]+([ ]+[^ ",;}]+)?/, "Authorization: [REDACTED]")
          gsub(/[Bb][Ee][Aa][Rr][Ee][Rr] [^ ",;}]+/, "Bearer [REDACTED]")
          gsub(/[Bb][Aa][Ss][Ii][Cc] [^ ",;}]+/, "Basic [REDACTED]")
          if (length($0) > 0) print
        }
      ' 2>/dev/null || true
    )
  fi
  if [[ -n "$snippet" ]]; then
    printf 'ci-packages: %s returned HTTP %s: %s\n' "$context" "$http_code" "$snippet" >&2
  else
    printf 'ci-packages: %s returned HTTP %s\n' "$context" "$http_code" >&2
  fi
}

ghcr_upload_blob() {
  local pkg="$1" blob_file="$2" expected_digest="$3" auth_cfg="$4"
  ensure_scratch
  local blob_size='' http_code=''
  local hdr_file="$scratch_dir/upload.hdr"
  local body_file="$scratch_dir/upload.body"
  local loc='' upload_url='' sep='' returned_digest=''

  [[ "$expected_digest" =~ ^sha256:[0-9a-f]{64}$ ]] || {
    echo "ci-packages: invalid OCI blob digest: $expected_digest" >&2
    return 1
  }
  blob_size=$(file_size_bytes "$blob_file") || return 1
  [[ "$blob_size" =~ ^[0-9]+$ ]] || {
    echo "ci-packages: invalid OCI blob size for ${blob_file}: ${blob_size}" >&2
    return 1
  }

  : > "$hdr_file"
  : > "$body_file"
  http_code=$(curl --silent --show-error --proto '=https' --tlsv1.2 \
    --connect-timeout 10 --max-time 30 --retry 2 --retry-delay 2 \
    --head --no-include --config "$auth_cfg" \
    -D "$hdr_file" -o "$body_file" -w '%{http_code}' \
    "https://ghcr.io/v2/${GHCR_OWNER}/${pkg}/blobs/${expected_digest}") || return 1
  if [[ "$http_code" == '200' ]]; then
    returned_digest=$(extract_http_header "$hdr_file" 'docker-content-digest')
    if [[ -n "$returned_digest" && "$returned_digest" != "$expected_digest" ]]; then
      echo "ci-packages: blob HEAD digest mismatch (got $returned_digest, expected $expected_digest)" >&2
      return 1
    fi
    return 0
  fi
  # Match ghcr_head_manifest: GHCR may return 404, 401, or 403 on read probes
  # before a package's first manifest is pushed; genuine auth failures fail
  # closed with a diagnostic body on the immediately following POST init.
  if [[ "$http_code" != '404' && "$http_code" != '401' && "$http_code" != '403' ]]; then
    ghcr_log_http_error "blob HEAD (${expected_digest})" "$http_code" "$body_file"
    return 1
  fi

  : > "$hdr_file"
  : > "$body_file"
  http_code=$(curl --silent --show-error --proto '=https' --tlsv1.2 \
    --connect-timeout 10 --max-time 30 --retry 2 --retry-delay 2 \
    -X POST --config "$auth_cfg" -H 'Content-Length: 0' \
    -D "$hdr_file" -o "$body_file" -w '%{http_code}' \
    "https://ghcr.io/v2/${GHCR_OWNER}/${pkg}/blobs/uploads/") || return 1
  if [[ "$http_code" != '202' ]]; then
    ghcr_log_http_error 'blob upload init' "$http_code" "$body_file"
    return 1
  fi
  loc=$(extract_http_header "$hdr_file" 'location')
  upload_url=$(normalize_ghcr_location "$loc") || return 1

  if (( blob_size <= MONOLITHIC_MAX_BYTES )); then
    sep='?'
    [[ "$upload_url" == *\?* ]] && sep='&'
    : > "$hdr_file"
    : > "$body_file"
    http_code=$(curl --silent --show-error --proto '=https' --tlsv1.2 \
      --connect-timeout 15 --max-time 900 \
      -X PUT --config "$auth_cfg" \
      -H 'Content-Type: application/octet-stream' \
      -H "Content-Length: ${blob_size}" \
      -H 'Expect:' \
      --upload-file "$blob_file" \
      -D "$hdr_file" -o "$body_file" -w '%{http_code}' \
      "${upload_url}${sep}digest=${expected_digest}") || return 1
    if [[ "$http_code" != '201' && "$http_code" != '200' ]]; then
      ghcr_log_http_error 'monolithic blob upload' "$http_code" "$body_file"
      return 1
    fi
    returned_digest=$(extract_http_header "$hdr_file" 'docker-content-digest')
    if [[ -n "$returned_digest" && "$returned_digest" != "$expected_digest" ]]; then
      echo "ci-packages: monolithic blob upload digest mismatch (got $returned_digest, expected $expected_digest)" >&2
      return 1
    fi
    return 0
  fi

  local chunk_file="$scratch_dir/upload.chunk"
  local offset=0 mb_skip=0 chunk_len=0 end_byte=0
  while (( offset < blob_size )); do
    dd if="$blob_file" of="$chunk_file" bs=1048576 skip="$mb_skip" count="$CHUNK_MIB" status=none || {
      rm -f -- "$chunk_file"
      echo "ci-packages: failed to slice upload chunk at offset ${offset}" >&2
      return 1
    }
    chunk_len=$(file_size_bytes "$chunk_file") || {
      rm -f -- "$chunk_file"
      return 1
    }
    if (( chunk_len == 0 )); then
      rm -f -- "$chunk_file"
      echo 'ci-packages: unexpected empty chunk during OCI upload' >&2
      return 1
    fi
    if (( offset + chunk_len > blob_size || (offset + chunk_len < blob_size && chunk_len != CHUNK_BYTES) )); then
      rm -f -- "$chunk_file"
      echo "ci-packages: unexpected chunk size (${chunk_len} bytes at offset ${offset}/${blob_size})" >&2
      return 1
    fi
    end_byte=$((offset + chunk_len - 1))
    : > "$hdr_file"
    : > "$body_file"
    http_code=$(curl --silent --show-error --proto '=https' --tlsv1.2 \
      --connect-timeout 15 --max-time 300 \
      -X PATCH --config "$auth_cfg" \
      -H 'Content-Type: application/octet-stream' \
      -H "Content-Length: ${chunk_len}" \
      -H "Content-Range: ${offset}-${end_byte}" \
      -H 'Expect:' \
      --upload-file "$chunk_file" \
      -D "$hdr_file" -o "$body_file" -w '%{http_code}' \
      "$upload_url") || {
        rm -f -- "$chunk_file"
        return 1
      }
    if [[ "$http_code" != '202' && "$http_code" != '204' ]]; then
      rm -f -- "$chunk_file"
      ghcr_log_http_error "chunk PATCH (${offset}-${end_byte})" "$http_code" "$body_file"
      return 1
    fi
    loc=$(extract_http_header "$hdr_file" 'location')
    if [[ -n "$loc" ]]; then
      upload_url=$(normalize_ghcr_location "$loc") || {
        rm -f -- "$chunk_file"
        return 1
      }
    fi
    offset=$((offset + chunk_len))
    mb_skip=$((mb_skip + CHUNK_MIB))
  done
  rm -f -- "$chunk_file"

  sep='?'
  [[ "$upload_url" == *\?* ]] && sep='&'
  : > "$hdr_file"
  : > "$body_file"
  http_code=$(curl --silent --show-error --proto '=https' --tlsv1.2 \
    --connect-timeout 15 --max-time 120 \
    -X PUT --config "$auth_cfg" \
    -H 'Content-Length: 0' \
    -H 'Expect:' \
    -D "$hdr_file" -o "$body_file" -w '%{http_code}' \
    "${upload_url}${sep}digest=${expected_digest}") || return 1
  if [[ "$http_code" != '201' && "$http_code" != '200' ]]; then
    ghcr_log_http_error 'chunked upload finalize PUT' "$http_code" "$body_file"
    return 1
  fi
  returned_digest=$(extract_http_header "$hdr_file" 'docker-content-digest')
  if [[ -n "$returned_digest" && "$returned_digest" != "$expected_digest" ]]; then
    echo "ci-packages: chunked upload finalize PUT digest mismatch (got $returned_digest, expected $expected_digest)" >&2
    return 1
  fi
}

cmd_push_oci() {
  if (( $# != 4 )); then
    usage
    exit 2
  fi
  require_tools curl jq openssl awk dd head tr || exit 1
  local pkg="$1" tag="$2" tar_zst="$3" revision="$4"
  local license_spdx=''
  validate_package_tag "$pkg" "$tag" || exit 2
  license_spdx=$(package_license_spdx "$pkg") || exit 2
  [[ "$revision" =~ ^[0-9a-f]{40}$ ]] || {
    echo "ci-packages: invalid 40-hex revision SHA: $revision" >&2
    exit 2
  }
  if [[ "$pkg" == "$PKG_MAIN_BASE" && "$tag" != "sha-${revision}" ]]; then
    echo "ci-packages: ${pkg} tag ($tag) must match sha-${revision}" >&2
    exit 2
  fi
  [[ -f "$tar_zst" && ! -L "$tar_zst" ]] || {
    echo "ci-packages: archive file missing or non-regular: $tar_zst" >&2
    exit 1
  }

  ensure_scratch
  local auth_cfg="$scratch_dir/auth.push.cfg"
  local cfg_file="$scratch_dir/empty-config.json"
  local manifest_file="$scratch_dir/manifest.push.json"
  local hdr_file="$scratch_dir/manifest.push.hdr"
  local body_file="$scratch_dir/manifest.push.body"
  local layer_hex='' layer_digest='' layer_size='' manifest_hex='' manifest_size='' expected_manifest_digest=''
  local returned_digest='' http_code=''

  printf '%s' "$EMPTY_CONFIG_JSON" > "$cfg_file"
  layer_hex=$(sha256_file "$tar_zst") || exit 1
  layer_digest="sha256:${layer_hex}"
  layer_size=$(file_size_bytes "$tar_zst") || exit 1
  [[ "$layer_size" =~ ^[1-9][0-9]*$ ]] || {
    echo "ci-packages: invalid archive size for $tar_zst: $layer_size" >&2
    exit 1
  }

  ghcr_fetch_auth_config "$pkg" 'pull,push' "$auth_cfg" || {
    echo "ci-packages: failed to obtain pull,push GHCR token for ${pkg}" >&2
    exit 1
  }
  ghcr_refuse_existing_tag "$pkg" "$tag" "$auth_cfg" || exit 1
  ghcr_upload_blob "$pkg" "$cfg_file" "$EMPTY_CONFIG_DIGEST" "$auth_cfg" || exit 1
  ghcr_upload_blob "$pkg" "$tar_zst" "$layer_digest" "$auth_cfg" || exit 1

  jq -nc \
    --arg media_type "$OCI_MANIFEST_MEDIA_TYPE" \
    --arg artifact_type "$ARTIFACT_MEDIA_TYPE" \
    --arg cfg_media "$EMPTY_CONFIG_MEDIA_TYPE" \
    --arg cfg_digest "$EMPTY_CONFIG_DIGEST" \
    --arg layer_media "$LAYER_MEDIA_TYPE" \
    --arg layer_digest "$layer_digest" \
    --argjson layer_size "$layer_size" \
    --arg title "${pkg}.tar.zst" \
    --arg source "https://github.com/${GHCR_SOURCE_REPO}" \
    --arg pkg "$pkg" \
    --arg tag "$tag" \
    --arg revision "$revision" \
    --arg licenses "$license_spdx" \
    '{
      schemaVersion: 2,
      mediaType: $media_type,
      artifactType: $artifact_type,
      config: {
        mediaType: $cfg_media,
        digest: $cfg_digest,
        size: 2
      },
      layers: [
        {
          mediaType: $layer_media,
          digest: $layer_digest,
          size: $layer_size,
          annotations: {
            "org.opencontainers.image.title": $title
          }
        }
      ],
      annotations: {
        "org.opencontainers.image.source": $source,
        "org.opencontainers.image.revision": $revision,
        "org.opencontainers.image.title": $pkg,
        "org.opencontainers.image.version": $tag,
        "org.opencontainers.image.licenses": $licenses
      }
    }' > "$manifest_file"

  manifest_hex=$(sha256_file "$manifest_file") || exit 1
  manifest_size=$(file_size_bytes "$manifest_file") || exit 1
  expected_manifest_digest="sha256:${manifest_hex}"

  ghcr_refuse_existing_tag "$pkg" "$tag" "$auth_cfg" || exit 1

  : > "$hdr_file"
  : > "$body_file"
  http_code=$(curl --silent --show-error --proto '=https' --tlsv1.2 \
    --connect-timeout 15 --max-time 120 \
    -X PUT --config "$auth_cfg" \
    -H "Content-Type: $OCI_MANIFEST_MEDIA_TYPE" \
    -H "Content-Length: ${manifest_size}" \
    -H 'Expect:' \
    --upload-file "$manifest_file" \
    -D "$hdr_file" -o "$body_file" -w '%{http_code}' \
    "https://ghcr.io/v2/${GHCR_OWNER}/${pkg}/manifests/${tag}") || exit 1
  if [[ "$http_code" != '201' && "$http_code" != '200' ]]; then
    ghcr_log_http_error "manifest PUT for ${pkg}:${tag}" "$http_code" "$body_file"
    exit 1
  fi

  returned_digest=$(extract_http_header "$hdr_file" 'docker-content-digest')
  if [[ -n "$returned_digest" && "$returned_digest" != "$expected_manifest_digest" ]]; then
    echo "ci-packages: registry digest mismatch (got $returned_digest, computed $expected_manifest_digest)" >&2
    exit 1
  fi
  printf '%s\n' "$expected_manifest_digest"
}

check_strict_nonneg_int() {
  local val="$1" max_digits="${2:-12}"
  [[ "$val" =~ ^(0|[1-9][0-9]*)$ ]] && (( ${#val} <= max_digits ))
}

check_strict_pos_int_range() {
  local val="$1" min_v="$2" max_v="$3"
  [[ "$val" =~ ^[1-9][0-9]*$ ]] && (( ${#val} <= 6 && val >= min_v && val <= max_v ))
}

check_json_unique_keys() {
  local file="$1" expected_count="$2"
  jq -se --argjson n "$expected_count" --stream '
    [ .[] | select(length == 2 and (.[0] | length) == 1) | .[0][0] ] as $keys |
    ($keys | length) == $n and (($keys | unique) | length) == $n
  ' "$file" >/dev/null
}

expected_mod_shard_count() {
  local shard_idx="$1" shard_count="$2" total="$3"
  if (( shard_idx < total )); then
    printf '%d\n' $(( (total - 1 - shard_idx) / shard_count + 1 ))
  else
    printf '0\n'
  fi
}

cmd_restore_verify_shards() {
  if (( $# != 1 )); then
    usage
    exit 2
  fi
  local out_bin
  out_bin=$(resolve_caller_path "$1")
  if [[ "$(uname -s)-$(uname -m)" != 'Linux-x86_64' ]]; then
    echo "ci-packages: skipping Linux-x86_64 verify_shards restore on $(uname -s)-$(uname -m)" >&2
    return 1
  fi
  if [[ "${ACORN_DISABLE_GHCR_RESTORE:-0}" == '1' ]]; then
    echo 'ci-packages: GHCR restore disabled (ACORN_DISABLE_GHCR_RESTORE=1); skipping verify_shards restore' >&2
    return 1
  fi
  if [[ ! -f "$PIN_FILE" || -L "$PIN_FILE" ]]; then
    echo "ci-packages: $PIN_FILE missing or non-regular; cannot restore verify_shards" >&2
    return 1
  fi
  require_tools git awk sort openssl curl jq tar zstd find tee || return 1
  parse_ci_packages_pin "$PIN_FILE" || return 1

  ensure_scratch
  local reg_stage="$scratch_dir/stage-verify-shards"
  if ! fetch_and_stage_tool_build "$PKG_REGULA_BUILD" 'regula' "$REGULA_SOURCE_REPO" \
      "$PIN_REGULA_BUILD_VERSION" "$PIN_REGULA_BUILD_REV" "$PIN_REGULA_BUILD_DIGEST" "$reg_stage"; then
    return 1
  fi

  local src_bin="$reg_stage/.lake/build/bin/verify_shards"
  if [[ -L "$src_bin" || ! -f "$src_bin" || ! -x "$src_bin" ]]; then
    echo 'ci-packages: staged regula-build lacks executable regular verify_shards binary' >&2
    return 1
  fi
  if [[ -L "$out_bin" || ( -e "$out_bin" && ! -f "$out_bin" ) ]]; then
    echo "ci-packages: refusing symlink or non-regular verify_shards destination: $out_bin" >&2
    return 1
  fi
  local out_dir tmp_bin
  out_dir=$(dirname -- "$out_bin")
  mkdir -p -- "$out_dir"
  tmp_bin=$(mktemp "${out_dir}/verify_shards.XXXXXX")
  if ! cp -- "$src_bin" "$tmp_bin" || ! chmod 755 "$tmp_bin" || ! mv -f -- "$tmp_bin" "$out_bin"; then
    rm -f -- "$tmp_bin"
    return 1
  fi
  echo "ci-packages: restored verify_shards from ${PKG_REGULA_BUILD}:${PIN_REGULA_BUILD_VERSION}@${PIN_REGULA_BUILD_DIGEST}" >&2
}

cmd_provision_no_comments() {
  if (( $# != 0 )); then
    usage
    exit 2
  fi
  require_tools openssl awk curl || exit 1
  local nc_pin='lean/no-comments.pin'
  if [[ -L lean || ! -d lean || ! -f "$nc_pin" || -L "$nc_pin" ]]; then
    echo "ci-packages: missing or non-regular pin file: $nc_pin" >&2
    exit 1
  fi
  local nc_line1 nc_line2 nc_line3 nc_extra=''
  {
    IFS= read -r nc_line1 &&
      IFS= read -r nc_line2 &&
      IFS= read -r nc_line3 &&
      ! IFS= read -r nc_extra &&
      [[ -z "$nc_extra" ]]
  } < "$nc_pin" || {
    echo "ci-packages: malformed pin file: $nc_pin" >&2
    exit 1
  }
  if [[ ! $nc_line1 =~ ^VERSION=(v[0-9]+\.[0-9]+\.[0-9]+)$ ]] ||
      [[ ! $nc_line2 =~ ^DARWIN_SHA256=([0-9a-f]{64})$ ]] ||
      [[ ! $nc_line3 =~ ^LINUX_SHA256=([0-9a-f]{64})$ ]]; then
    echo "ci-packages: malformed pin values in $nc_pin" >&2
    exit 1
  fi
  local nc_version="${nc_line1#VERSION=}"
  local nc_target nc_sha256
  case "$(uname -s)-$(uname -m)" in
    Darwin-arm64)
      nc_target='darwin-arm64'
      nc_sha256="${nc_line2#DARWIN_SHA256=}" ;;
    Linux-x86_64)
      nc_target='linux-x86_64'
      nc_sha256="${nc_line3#LINUX_SHA256=}" ;;
    *)
      echo "ci-packages: unsupported platform for no-comments: $(uname -s)-$(uname -m)" >&2
      exit 1 ;;
  esac

  local nc_dir="lean/.lake/packages/.no-comments/${nc_version}"
  local nc_bin="${nc_dir}/no-comments"
  ensure_workspace_dir "$nc_dir" || exit 1
  if [[ -L "$nc_bin" || ( -e "$nc_bin" && ! -f "$nc_bin" ) ]]; then
    echo "ci-packages: refusing non-regular or symlinked no-comments cache entry: $nc_bin" >&2
    exit 1
  fi

  local actual_sha=''
  if [[ -f "$nc_bin" ]]; then
    if actual_sha=$(sha256_file "$nc_bin") && [[ "$actual_sha" == "$nc_sha256" ]]; then
      [[ -x "$nc_bin" ]] || chmod 755 "$nc_bin"
      printf '%s\n' "$nc_bin"
      return 0
    fi
    echo "ci-packages: cached $nc_bin failed SHA-256 verification; re-downloading" >&2
  fi

  ensure_scratch
  local dl_file="$scratch_dir/no-comments"
  local attempt dl_rc=1
  for attempt in 1 2 3; do
    dl_rc=0
    curl --fail --silent --show-error --location --proto '=https' --tlsv1.2 \
      --connect-timeout 10 --max-time 90 --retry 2 --retry-delay 2 --retry-max-time 120 \
      --output "$dl_file" \
      "https://github.com/rbeauchamp/lean-no-comments/releases/download/${nc_version}/no-comments-${nc_target}" || dl_rc=$?
    if [[ "$dl_rc" == 0 ]]; then
      break
    fi
    if (( attempt < 3 )); then
      echo "ci-packages: download of no-comments-${nc_target} failed (attempt ${attempt}/3, exit ${dl_rc}); retrying" >&2
      sleep $((attempt * 2))
    fi
  done
  if [[ "$dl_rc" != 0 ]]; then
    exit "$dl_rc"
  fi
  if ! actual_sha=$(sha256_file "$dl_file") || [[ "$actual_sha" != "$nc_sha256" ]]; then
    echo "ci-packages: downloaded no-comments-${nc_target} failed SHA-256 verification" >&2
    exit 1
  fi
  chmod 755 "$dl_file"
  ensure_workspace_dir "$nc_dir" || exit 1
  if [[ -L "$nc_bin" || ( -e "$nc_bin" && ! -f "$nc_bin" ) ]]; then
    echo "ci-packages: refusing non-regular or symlinked no-comments cache entry: $nc_bin" >&2
    exit 1
  fi
  mv -f -- "$dl_file" "$nc_bin"
  printf '%s\n' "$nc_bin"
}

cmd_pack_phase1_build() {
  if (( $# != 2 )); then
    usage
    exit 2
  fi
  require_tools git find sort tar zstd openssl awk tee || exit 1
  local out_archive expected_sha head_sha
  out_archive=$(resolve_caller_path "$1")
  expected_sha="$2"
  [[ "$expected_sha" =~ ^[0-9a-f]{40}$ ]] || {
    echo "ci-packages: invalid expected commit SHA: $expected_sha" >&2
    exit 2
  }
  head_sha=$(git --no-optional-locks rev-parse --verify 'HEAD^{commit}') || exit 1
  if [[ "$head_sha" != "$expected_sha" ]]; then
    echo "ci-packages: HEAD ($head_sha) disagrees with expected commit ($expected_sha)" >&2
    exit 1
  fi
  check_workspace_dir_containment 'lean/.lake/build/lib/lean' require-present || exit 1
  check_workspace_dir_containment 'lean/.lake/build/ir' require-present || exit 1

  local req_file
  for req_file in \
    lean/.lake/build/native-provenance.txt \
    lean/.lake/build/native-source-inventory.txt \
    lean/.lake/build/native-build-identity.txt; do
    if [[ -L "$req_file" || ! -f "$req_file" || ! -s "$req_file" ]]; then
      echo "ci-packages: required Phase 1 provenance file missing or non-regular: $req_file" >&2
      exit 1
    fi
  done

  ensure_scratch
  local pkg_list_file="$scratch_dir/pack.phase1.local-pkgs"
  local pkg
  local -a local_pkgs=()
  list_present_local_packages > "$pkg_list_file" || exit 1
  while IFS= read -r pkg; do
    [[ -n "$pkg" ]] || continue
    check_workspace_dir_containment "packages/${pkg}/.lake/build/lib/lean" require-present || exit 1
    check_workspace_dir_containment "packages/${pkg}/.lake/build/ir" require-present || exit 1
    local_pkgs+=("$pkg")
  done < "$pkg_list_file"

  local file_list="$scratch_dir/pack.phase1.files"
  : > "$file_list"
  find lean/.lake/build/lib/lean -type f ! -name '*.rsp' -print >> "$file_list"
  find lean/.lake/build/ir -type f \
    ! -name '*.rsp' ! -name '*.c.o' ! -name '*.c.o.*' ! -name '*.bc' ! -name '*.bc.*' \
    -print >> "$file_list"
  for pkg in "${local_pkgs[@]}"; do
    find "packages/${pkg}/.lake/build/lib/lean" -type f ! -name '*.rsp' -print >> "$file_list"
    find "packages/${pkg}/.lake/build/ir" -type f \
      ! -name '*.rsp' ! -name '*.c.o' ! -name '*.c.o.*' ! -name '*.bc' ! -name '*.bc.*' \
      -print >> "$file_list"
  done
  local extra
  for extra in \
    lean/.lake/build/native-provenance.txt \
    lean/.lake/build/native-provenance.txt.hash \
    lean/.lake/build/native-provenance.txt.trace \
    lean/.lake/build/native-source-inventory.txt \
    lean/.lake/build/native-source-inventory.txt.hash \
    lean/.lake/build/native-source-inventory.txt.trace \
    lean/.lake/build/native-build-identity.txt \
    lean/.lake/build/native-build-identity.txt.hash \
    lean/.lake/build/native-build-identity.txt.trace \
    lean/.lake/build/bin/checkpoint-sync \
    lean/.lake/build/bin/checkpoint-sync.trace; do
    if [[ -f "$extra" && ! -L "$extra" ]]; then
      printf '%s\n' "$extra" >> "$file_list"
    fi
  done
  LC_ALL=C sort -u -o "$file_list" "$file_list"
  if [[ ! -s "$file_list" ]]; then
    echo 'ci-packages: no regular files discovered to pack for phase1-build' >&2
    exit 1
  fi

  local out_dir
  out_dir=$(dirname -- "$out_archive")
  mkdir -p -- "$out_dir"
  COPYFILE_DISABLE=1 tar -cf - -T "$file_list" | zstd -3 -T0 -q -f -o "$out_archive"
  audit_tar_zst phase1-build "$out_archive" || {
    rm -f -- "$out_archive"
    exit 1
  }
  local archive_sha archive_bytes file_count
  archive_sha=$(sha256_file "$out_archive") || exit 1
  archive_bytes=$(file_size_bytes "$out_archive") || exit 1
  file_count=$(wc -l < "$file_list" | awk '{print $1}')
  echo "ci-packages: packed phase1-build (${file_count} files, ${archive_bytes} bytes, sha256:${archive_sha})" >&2
  printf 'sha256:%s\n' "$archive_sha"
}

cmd_unpack_phase1_build() {
  if (( $# != 2 )); then
    usage
    exit 2
  fi
  require_tools find tar zstd openssl awk tee || exit 1
  local in_archive expected_digest expected_hex actual_hex
  in_archive=$(resolve_caller_path "$1")
  expected_digest="$2"
  if [[ ! "$expected_digest" =~ ^sha256:([0-9a-f]{64})$ ]]; then
    echo "ci-packages: invalid expected phase1-build digest: $expected_digest" >&2
    exit 2
  fi
  expected_hex="${BASH_REMATCH[1]}"
  if [[ -L "$in_archive" || ! -f "$in_archive" ]]; then
    echo "ci-packages: phase1-build archive missing or non-regular: $in_archive" >&2
    exit 1
  fi
  actual_hex=$(sha256_file "$in_archive") || exit 1
  if [[ "$actual_hex" != "$expected_hex" ]]; then
    echo "ci-packages: phase1-build archive SHA-256 mismatch (got sha256:${actual_hex}, expected ${expected_digest})" >&2
    exit 1
  fi
  audit_tar_zst phase1-build "$in_archive" || exit 1

  ensure_scratch
  local stage_dir="$scratch_dir/stage-phase1"
  mkdir -p "$stage_dir"
  # Touch unpacked mtimes to current wall clock (>= checkout mtime) so Lake
  # verifies traces without redundant source re-hashing on matching checkouts.
  zstd -dc -- "$in_archive" | tar --no-same-owner -xmf - -C "$stage_dir"
  verify_staged_tree_regular_only "$stage_dir" || exit 1

  local staged_build="$stage_dir/lean/.lake/build"
  if [[ ! -d "$staged_build/lib/lean" || ! -d "$staged_build/ir" ]]; then
    echo 'ci-packages: staged phase1-build missing lib/lean or ir directory' >&2
    exit 1
  fi
  local req_file
  for req_file in \
    "$staged_build/native-provenance.txt" \
    "$staged_build/native-source-inventory.txt" \
    "$staged_build/native-build-identity.txt"; do
    if [[ -L "$req_file" || ! -f "$req_file" || ! -s "$req_file" ]]; then
      echo "ci-packages: staged phase1-build missing required provenance file: $req_file" >&2
      exit 1
    fi
  done

  ensure_workspace_dir 'lean/.lake/build' || exit 1
  local existing_symlink=''
  if ! existing_symlink=$(find lean/.lake/build -type l -print | head -n 1) || [[ -n "$existing_symlink" ]]; then
    echo 'ci-packages: refusing existing symlink or unreadable entry inside lean/.lake/build' >&2
    exit 1
  fi

  local sub extra base_name
  for sub in lib/lean ir; do
    ensure_workspace_dir "lean/.lake/build/${sub}" || exit 1
    rm -rf -- "lean/.lake/build/${sub}"
    mv -- "${staged_build}/${sub}" "lean/.lake/build/${sub}"
  done
  for extra in \
    native-provenance.txt \
    native-provenance.txt.hash \
    native-provenance.txt.trace \
    native-source-inventory.txt \
    native-source-inventory.txt.hash \
    native-source-inventory.txt.trace \
    native-build-identity.txt \
    native-build-identity.txt.hash \
    native-build-identity.txt.trace; do
    if [[ -f "${staged_build}/${extra}" && ! -L "${staged_build}/${extra}" ]]; then
      if [[ -L "lean/.lake/build/${extra}" || ( -e "lean/.lake/build/${extra}" && ! -f "lean/.lake/build/${extra}" ) ]]; then
        echo "ci-packages: refusing non-regular build destination: lean/.lake/build/${extra}" >&2
        exit 1
      fi
      mv -f -- "${staged_build}/${extra}" "lean/.lake/build/${extra}"
    fi
  done
  if [[ -d "${staged_build}/bin" ]]; then
    ensure_workspace_dir 'lean/.lake/build/bin' || exit 1
    for base_name in checkpoint-sync checkpoint-sync.trace; do
      if [[ -f "${staged_build}/bin/${base_name}" && ! -L "${staged_build}/bin/${base_name}" ]]; then
        if [[ -L "lean/.lake/build/bin/${base_name}" || ( -e "lean/.lake/build/bin/${base_name}" && ! -f "lean/.lake/build/bin/${base_name}" ) ]]; then
          echo "ci-packages: refusing non-regular bin destination: lean/.lake/build/bin/${base_name}" >&2
          exit 1
        fi
        mv -f -- "${staged_build}/bin/${base_name}" "lean/.lake/build/bin/${base_name}"
      fi
    done
    if [[ -f 'lean/.lake/build/bin/checkpoint-sync' ]]; then
      chmod 755 'lean/.lake/build/bin/checkpoint-sync'
    fi
  fi

  local pkg_list_file="$scratch_dir/unpack.phase1.local-pkgs"
  local pkg pkg_staged pkg_dest pkg_symlink='' staged_entry staged_name found allowed_pkg
  local -a local_pkgs=()
  list_present_local_packages > "$pkg_list_file" || exit 1
  while IFS= read -r pkg; do
    [[ -n "$pkg" ]] || continue
    local_pkgs+=("$pkg")
  done < "$pkg_list_file"
  if [[ -d "$stage_dir/packages" ]]; then
    while IFS= read -r -d '' staged_entry; do
      staged_name="${staged_entry##*/}"
      found=0
      for allowed_pkg in "${local_pkgs[@]}"; do
        if [[ "$staged_name" == "$allowed_pkg" ]]; then
          found=1
          break
        fi
      done
      if (( found == 0 )); then
        echo "ci-packages: phase1-build contains build output for absent/unadmitted local package: $staged_name" >&2
        exit 1
      fi
    done < <(
      shopt -s nullglob dotglob
      for staged_entry in "$stage_dir/packages"/*; do
        printf '%s\0' "$staged_entry"
      done
    )
  fi
  for pkg in "${local_pkgs[@]}"; do
    pkg_staged="${stage_dir}/packages/${pkg}/.lake/build"
    pkg_dest="packages/${pkg}/.lake/build"
    if [[ ! -d "${pkg_staged}/lib/lean" || ! -d "${pkg_staged}/ir" ]]; then
      echo "ci-packages: staged phase1-build missing lib/lean or ir for local package packages/${pkg}" >&2
      exit 1
    fi
    ensure_workspace_dir "$pkg_dest" || exit 1
    pkg_symlink=''
    if ! pkg_symlink=$(find "$pkg_dest" -type l -print | head -n 1) || [[ -n "$pkg_symlink" ]]; then
      echo "ci-packages: refusing existing symlink or unreadable entry inside ${pkg_dest}" >&2
      exit 1
    fi
    for sub in lib/lean ir; do
      ensure_workspace_dir "${pkg_dest}/${sub}" || exit 1
      rm -rf -- "${pkg_dest:?}/${sub:?}"
      mv -- "${pkg_staged}/${sub}" "${pkg_dest}/${sub}"
    done
  done
  echo "ci-packages: unpacked verified phase1-build (${expected_digest})" >&2
}

cmd_pack_phase1_tools() {
  if (( $# != 2 )); then
    usage
    exit 2
  fi
  require_tools git sort tar zstd openssl awk tee || exit 1
  local out_archive expected_sha head_sha
  out_archive=$(resolve_caller_path "$1")
  expected_sha="$2"
  [[ "$expected_sha" =~ ^[0-9a-f]{40}$ ]] || {
    echo "ci-packages: invalid expected commit SHA: $expected_sha" >&2
    exit 2
  }
  head_sha=$(git --no-optional-locks rev-parse --verify 'HEAD^{commit}') || exit 1
  if [[ "$head_sha" != "$expected_sha" ]]; then
    echo "ci-packages: HEAD ($head_sha) disagrees with expected commit ($expected_sha)" >&2
    exit 1
  fi
  check_workspace_dir_containment 'lean/.lake/build/bin' require-present || exit 1

  local req_bin
  for req_bin in \
    lean/.lake/build/bin/intent-check \
    lean/.lake/build/bin/frame-check; do
    if [[ -L "$req_bin" || ! -f "$req_bin" || ! -s "$req_bin" || ! -x "$req_bin" ]]; then
      echo "ci-packages: required Phase 1 tool binary missing, non-regular, or non-executable: $req_bin" >&2
      exit 1
    fi
  done

  ensure_scratch
  local file_list="$scratch_dir/pack.phase1-tools.files"
  : > "$file_list"
  local item
  for item in \
    lean/.lake/build/bin/intent-check \
    lean/.lake/build/bin/intent-check.trace \
    lean/.lake/build/bin/frame-check \
    lean/.lake/build/bin/frame-check.trace; do
    if [[ -f "$item" && ! -L "$item" ]]; then
      printf '%s\n' "$item" >> "$file_list"
    fi
  done
  LC_ALL=C sort -u -o "$file_list" "$file_list"
  if [[ ! -s "$file_list" ]]; then
    echo 'ci-packages: no regular files discovered to pack for phase1-tools' >&2
    exit 1
  fi

  local out_dir
  out_dir=$(dirname -- "$out_archive")
  mkdir -p -- "$out_dir"
  COPYFILE_DISABLE=1 tar -cf - -T "$file_list" | zstd -3 -T0 -q -f -o "$out_archive"
  audit_tar_zst phase1-tools "$out_archive" || {
    rm -f -- "$out_archive"
    exit 1
  }
  local archive_sha archive_bytes file_count
  archive_sha=$(sha256_file "$out_archive") || exit 1
  archive_bytes=$(file_size_bytes "$out_archive") || exit 1
  file_count=$(wc -l < "$file_list" | awk '{print $1}')
  echo "ci-packages: packed phase1-tools (${file_count} files, ${archive_bytes} bytes, sha256:${archive_sha})" >&2
  printf 'sha256:%s\n' "$archive_sha"
}

cmd_unpack_phase1_tools() {
  if (( $# != 2 )); then
    usage
    exit 2
  fi
  require_tools find tar zstd openssl awk tee || exit 1
  local in_archive expected_digest expected_hex actual_hex
  in_archive=$(resolve_caller_path "$1")
  expected_digest="$2"
  if [[ ! "$expected_digest" =~ ^sha256:([0-9a-f]{64})$ ]]; then
    echo "ci-packages: invalid expected phase1-tools digest: $expected_digest" >&2
    exit 2
  fi
  expected_hex="${BASH_REMATCH[1]}"
  if [[ -L "$in_archive" || ! -f "$in_archive" ]]; then
    echo "ci-packages: phase1-tools archive missing or non-regular: $in_archive" >&2
    exit 1
  fi
  actual_hex=$(sha256_file "$in_archive") || exit 1
  if [[ "$actual_hex" != "$expected_hex" ]]; then
    echo "ci-packages: phase1-tools archive SHA-256 mismatch (got sha256:${actual_hex}, expected ${expected_digest})" >&2
    exit 1
  fi
  audit_tar_zst phase1-tools "$in_archive" || exit 1

  ensure_scratch
  local stage_dir="$scratch_dir/stage-phase1-tools"
  mkdir -p "$stage_dir"
  zstd -dc -- "$in_archive" | tar --no-same-owner -xmf - -C "$stage_dir"
  verify_staged_tree_regular_only "$stage_dir" || exit 1

  local staged_bin="$stage_dir/lean/.lake/build/bin"
  local req_name
  for req_name in intent-check frame-check; do
    if [[ -L "${staged_bin}/${req_name}" || ! -f "${staged_bin}/${req_name}" || ! -s "${staged_bin}/${req_name}" ]]; then
      echo "ci-packages: staged phase1-tools missing required binary: ${req_name}" >&2
      exit 1
    fi
  done

  ensure_workspace_dir 'lean/.lake/build/bin' || exit 1
  local base_name
  for base_name in intent-check intent-check.trace frame-check frame-check.trace; do
    if [[ -f "${staged_bin}/${base_name}" && ! -L "${staged_bin}/${base_name}" ]]; then
      if [[ -L "lean/.lake/build/bin/${base_name}" || ( -e "lean/.lake/build/bin/${base_name}" && ! -f "lean/.lake/build/bin/${base_name}" ) ]]; then
        echo "ci-packages: refusing non-regular bin destination: lean/.lake/build/bin/${base_name}" >&2
        exit 1
      fi
      mv -f -- "${staged_bin}/${base_name}" "lean/.lake/build/bin/${base_name}"
    fi
  done
  chmod 755 'lean/.lake/build/bin/intent-check' 'lean/.lake/build/bin/frame-check'
  echo "ci-packages: unpacked verified phase1-tools (${expected_digest})" >&2
}

cmd_pack_phase1_dep_libs() {
  if (( $# != 2 )); then
    usage
    exit 2
  fi
  require_tools git find sort tar zstd openssl awk tee || exit 1
  local out_archive expected_sha head_sha
  out_archive=$(resolve_caller_path "$1")
  expected_sha="$2"
  [[ "$expected_sha" =~ ^[0-9a-f]{40}$ ]] || {
    echo "ci-packages: invalid expected commit SHA: $expected_sha" >&2
    exit 2
  }
  head_sha=$(git --no-optional-locks rev-parse --verify 'HEAD^{commit}') || exit 1
  if [[ "$head_sha" != "$expected_sha" ]]; then
    echo "ci-packages: HEAD ($head_sha) disagrees with expected commit ($expected_sha)" >&2
    exit 1
  fi

  local dep
  for dep in regula lean-intent; do
    check_workspace_dir_containment "lean/.lake/packages/${dep}/.lake/build/lib/lean" require-present || exit 1
    check_workspace_dir_containment "lean/.lake/packages/${dep}/.lake/build/ir" require-present || exit 1
  done

  ensure_scratch
  local file_list="$scratch_dir/pack.phase1-dep-libs.files"
  : > "$file_list"
  for dep in regula lean-intent; do
    find "lean/.lake/packages/${dep}/.lake/build/lib/lean" -type f ! -name '*.rsp' -print >> "$file_list"
    find "lean/.lake/packages/${dep}/.lake/build/ir" -type f ! -name '*.rsp' -print >> "$file_list"
  done
  LC_ALL=C sort -u -o "$file_list" "$file_list"
  if [[ ! -s "$file_list" ]]; then
    echo 'ci-packages: no regular files discovered to pack for phase1-dep-libs' >&2
    exit 1
  fi

  local out_dir
  out_dir=$(dirname -- "$out_archive")
  mkdir -p -- "$out_dir"
  COPYFILE_DISABLE=1 tar -cf - -T "$file_list" | zstd -3 -T0 -q -f -o "$out_archive"
  audit_tar_zst phase1-dep-libs "$out_archive" || {
    rm -f -- "$out_archive"
    exit 1
  }
  local archive_sha archive_bytes file_count
  archive_sha=$(sha256_file "$out_archive") || exit 1
  archive_bytes=$(file_size_bytes "$out_archive") || exit 1
  file_count=$(wc -l < "$file_list" | awk '{print $1}')
  echo "ci-packages: packed phase1-dep-libs (${file_count} files, ${archive_bytes} bytes, sha256:${archive_sha})" >&2
  printf 'sha256:%s\n' "$archive_sha"
}

cmd_unpack_phase1_dep_libs() {
  if (( $# != 2 )); then
    usage
    exit 2
  fi
  require_tools find tar zstd openssl awk tee || exit 1
  local in_archive expected_digest expected_hex actual_hex
  in_archive=$(resolve_caller_path "$1")
  expected_digest="$2"
  if [[ ! "$expected_digest" =~ ^sha256:([0-9a-f]{64})$ ]]; then
    echo "ci-packages: invalid expected phase1-dep-libs digest: $expected_digest" >&2
    exit 2
  fi
  expected_hex="${BASH_REMATCH[1]}"
  if [[ -L "$in_archive" || ! -f "$in_archive" ]]; then
    echo "ci-packages: phase1-dep-libs archive missing or non-regular: $in_archive" >&2
    exit 1
  fi
  actual_hex=$(sha256_file "$in_archive") || exit 1
  if [[ "$actual_hex" != "$expected_hex" ]]; then
    echo "ci-packages: phase1-dep-libs archive SHA-256 mismatch (got sha256:${actual_hex}, expected ${expected_digest})" >&2
    exit 1
  fi
  audit_tar_zst phase1-dep-libs "$in_archive" || exit 1

  ensure_scratch
  local stage_dir="$scratch_dir/stage-phase1-dep-libs"
  mkdir -p "$stage_dir"
  zstd -dc -- "$in_archive" | tar --no-same-owner -xmf - -C "$stage_dir"
  verify_staged_tree_regular_only "$stage_dir" || exit 1

  local dep staged_pkg
  for dep in regula lean-intent; do
    staged_pkg="${stage_dir}/lean/.lake/packages/${dep}"
    if [[ ! -d "${staged_pkg}/.lake/build/lib/lean" || ! -d "${staged_pkg}/.lake/build/ir" ]]; then
      echo "ci-packages: staged phase1-dep-libs missing lib/lean or ir for ${dep}" >&2
      exit 1
    fi
    if [[ -e "${staged_pkg}/.lake/build/bin" || -L "${staged_pkg}/.lake/build/bin" ]]; then
      echo "ci-packages: staged phase1-dep-libs unexpectedly contains bin/ for ${dep}" >&2
      exit 1
    fi
  done
  local req_olean
  for req_olean in \
    "${stage_dir}/lean/.lake/packages/regula/.lake/build/lib/lean/Regula/Contract.olean" \
    "${stage_dir}/lean/.lake/packages/regula/.lake/build/lib/lean/Regula/Decision.olean" \
    "${stage_dir}/lean/.lake/packages/regula/.lake/build/lib/lean/Regula/Load.olean" \
    "${stage_dir}/lean/.lake/packages/regula/.lake/build/lib/lean/Regula/ReplayPartition.olean" \
    "${stage_dir}/lean/.lake/packages/lean-intent/.lake/build/lib/lean/LeanIntent/Confirmation.olean" \
    "${stage_dir}/lean/.lake/packages/lean-intent/.lake/build/lib/lean/LeanIntent/Confirmation/Read.olean"; do
    if [[ -L "$req_olean" || ! -f "$req_olean" || ! -s "$req_olean" ]]; then
      echo "ci-packages: staged phase1-dep-libs missing required .olean: $req_olean" >&2
      exit 1
    fi
  done

  for dep in regula lean-intent; do
    install_staged_tool_build "$dep" "${stage_dir}/lean/.lake/packages/${dep}" || exit 1
  done
  echo "ci-packages: unpacked verified phase1-dep-libs (${expected_digest})" >&2
}

cmd_write_regula_shard_meta() {
  if (( $# != 9 )); then
    usage
    exit 2
  fi
  require_tools jq openssl awk || exit 1
  local out_meta receipt_path commit_sha run_id shard_idx shard_count dur_s verdict_line prov_s
  out_meta=$(resolve_caller_path "$1")
  receipt_path=$(resolve_caller_path "$2")
  commit_sha="$3"
  run_id="$4"
  shard_idx="$5"
  shard_count="$6"
  dur_s="$7"
  verdict_line="$8"
  prov_s="$9"

  [[ "$commit_sha" =~ ^[0-9a-f]{40}$ ]] || { echo "ci-packages: invalid commit_sha: $commit_sha" >&2; exit 1; }
  [[ -n "$run_id" && "$run_id" != *[$'\r\n']* ]] || { echo "ci-packages: invalid run_id" >&2; exit 1; }
  check_strict_pos_int_range "$shard_count" 1 1024 || { echo "ci-packages: invalid shard_count: $shard_count" >&2; exit 1; }
  if ! check_strict_nonneg_int "$shard_idx" 6 || (( shard_idx >= shard_count )); then
    echo "ci-packages: invalid shard_index: $shard_idx/$shard_count" >&2
    exit 1
  fi
  check_strict_nonneg_int "$dur_s" 9 || { echo "ci-packages: invalid duration_s: $dur_s" >&2; exit 1; }
  check_strict_nonneg_int "$prov_s" 9 || { echo "ci-packages: invalid provision_s: $prov_s" >&2; exit 1; }
  local expected_prefix="regula: proof shard ${shard_idx}/${shard_count}: pass, incomplete without verify_shards, on "
  if [[ "$verdict_line" == *[$'\r\n']* || "$verdict_line" != "${expected_prefix}"* || "${#verdict_line}" -le "${#expected_prefix}" ]]; then
    echo "ci-packages: unexpected Regula shard verdict line: $verdict_line" >&2
    exit 1
  fi
  if [[ -L "$receipt_path" || ! -f "$receipt_path" || ! -s "$receipt_path" ]]; then
    echo "ci-packages: missing, empty, or non-regular Regula receipt: $receipt_path" >&2
    exit 1
  fi
  if [[ -L "$out_meta" || ( -e "$out_meta" && ! -f "$out_meta" ) ]]; then
    echo "ci-packages: refusing non-regular metadata destination: $out_meta" >&2
    exit 1
  fi
  local receipt_sha out_dir
  receipt_sha=$(sha256_file "$receipt_path") || exit 1
  out_dir=$(dirname -- "$out_meta")
  mkdir -p -- "$out_dir"
  jq -n \
    --arg commit_sha "$commit_sha" \
    --arg run_id "$run_id" \
    --argjson shard_index "$shard_idx" \
    --argjson shard_count "$shard_count" \
    --arg receipt_sha256 "$receipt_sha" \
    --argjson duration_s "$dur_s" \
    --argjson provision_s "$prov_s" \
    --arg verdict_line "$verdict_line" \
    '{
      schema_version: 1,
      commit_sha: $commit_sha,
      run_id: $run_id,
      shard_index: $shard_index,
      shard_count: $shard_count,
      receipt_sha256: $receipt_sha256,
      duration_s: $duration_s,
      provision_s: $provision_s,
      verdict_line: $verdict_line
    }' > "$out_meta"
}

cmd_verify_regula_shards() {
  if (( $# != 6 && $# != 8 )); then
    usage
    exit 2
  fi
  require_tools jq openssl awk find sort sed cmp || exit 1
  local verify_bin expected_profile expected_k expected_sha expected_run_id receipt_dir summary_out=''
  verify_bin=$(resolve_caller_path "$1")
  expected_profile="$2"
  expected_k="$3"
  expected_sha="$4"
  expected_run_id="$5"
  receipt_dir=$(resolve_caller_path "$6")
  if (( $# == 8 )); then
    if [[ "$7" != '--summary-out' ]]; then
      usage
      exit 2
    fi
    summary_out=$(resolve_caller_path "$8")
  fi

  if [[ -L "$verify_bin" || ! -f "$verify_bin" || ! -x "$verify_bin" ]]; then
    echo "ci-packages: verify_shards binary missing or non-executable: $verify_bin" >&2
    exit 1
  fi
  case "$expected_profile" in
    kernel-only|choice-free|standard-logical) ;;
    *) echo "ci-packages: unsupported Regula profile: $expected_profile" >&2; exit 1 ;;
  esac
  check_strict_pos_int_range "$expected_k" 1 1024 || { echo "ci-packages: invalid expected_K: $expected_k" >&2; exit 1; }
  [[ "$expected_sha" =~ ^[0-9a-f]{40}$ ]] || { echo "ci-packages: invalid expected_commit_sha: $expected_sha" >&2; exit 1; }
  [[ -n "$expected_run_id" && "$expected_run_id" != *[$'\r\n']* ]] || { echo "ci-packages: invalid expected_run_id" >&2; exit 1; }
  if [[ -L "$receipt_dir" || ! -d "$receipt_dir" ]]; then
    echo "ci-packages: Regula receipt directory missing or non-directory: $receipt_dir" >&2
    exit 1
  fi

  ensure_scratch
  local bad_entry=''
  bad_entry=$(find "$receipt_dir" -mindepth 1 \( -type l -o ! -type f \) -print | head -n 1)
  if [[ -n "$bad_entry" ]]; then
    echo "ci-packages: refusing non-regular or nested entry in Regula receipt dir: $bad_entry" >&2
    exit 1
  fi

  local actual_list="$scratch_dir/regula.actual.files"
  local expected_list="$scratch_dir/regula.expected.files"
  (cd "$receipt_dir" && find . -mindepth 1 -maxdepth 1 -type f -print | sed 's|^\./||' | LC_ALL=C sort) > "$actual_list"
  : > "$expected_list"
  local s
  local -a receipt_files=()
  for (( s = 0; s < expected_k; s++ )); do
    printf 'regula-shard-%d.json\n' "$s" >> "$expected_list"
    printf 'regula-shard-%d.meta.json\n' "$s" >> "$expected_list"
    receipt_files+=("${receipt_dir}/regula-shard-${s}.json")
  done
  LC_ALL=C sort -o "$expected_list" "$expected_list"
  if ! cmp -s "$expected_list" "$actual_list"; then
    echo "ci-packages: Regula receipt directory inventory mismatch (expected exact 0..$((expected_k - 1)) .json and .meta.json files)" >&2
    diff -u "$expected_list" "$actual_list" >&2 || true
    exit 1
  fi

  local max_dur=0 max_prov=0 meta_file rec_file actual_sha expected_prefix dur prov
  for (( s = 0; s < expected_k; s++ )); do
    rec_file="${receipt_dir}/regula-shard-${s}.json"
    meta_file="${receipt_dir}/regula-shard-${s}.meta.json"
    if ! check_json_unique_keys "$meta_file" 9; then
      echo "ci-packages: Regula shard ${s} metadata JSON has duplicate or unexpected key count" >&2
      exit 1
    fi
    actual_sha=$(sha256_file "$rec_file") || exit 1
    expected_prefix="regula: proof shard ${s}/${expected_k}: pass, incomplete without verify_shards, on "
    if ! jq -e \
      --arg commit_sha "$expected_sha" \
      --arg run_id "$expected_run_id" \
      --argjson s "$s" \
      --argjson k "$expected_k" \
      --arg rec_sha "$actual_sha" \
      --arg pfx "$expected_prefix" '
        type == "object" and
        (keys | length) == 9 and
        .schema_version == 1 and
        .commit_sha == $commit_sha and
        .run_id == $run_id and
        .shard_index == $s and
        .shard_count == $k and
        .receipt_sha256 == $rec_sha and
        (.duration_s | type == "number" and . >= 0 and (. == floor)) and
        (.provision_s | type == "number" and . >= 0 and (. == floor)) and
        (.verdict_line | type == "string" and startswith($pfx) and (length > ($pfx | length)))
      ' "$meta_file" >/dev/null; then
      echo "ci-packages: Regula shard ${s} metadata failed commit/run/digest binding verification" >&2
      exit 1
    fi
    if ! jq -e 'type == "object" and .route == "proof"' "$rec_file" >/dev/null; then
      echo "ci-packages: Regula shard ${s} receipt route is not in-tree proof" >&2
      exit 1
    fi
    dur=$(jq -er '.duration_s' "$meta_file") || exit 1
    prov=$(jq -er '.provision_s' "$meta_file") || exit 1
    if (( dur > max_dur )); then
      max_dur="$dur"
    fi
    if (( prov > max_prov )); then
      max_prov="$prov"
    fi
  done

  local report="$scratch_dir/verify_shards.out"
  local vs_rc=0
  "$verify_bin" "$expected_profile" "$expected_k" "${receipt_files[@]}" > "$report" 2>&1 || vs_rc=$?
  cat "$report"

  local env_digest env_digest16 mod_count const_count total_batches last_line expected_line
  env_digest=$(jq -er '.env_table_digest | select(type == "string" and test("^[0-9a-f]{64}$"))' "${receipt_files[0]}") || exit 1
  mod_count=$(jq -er '.claimed_module_count | select(type == "number" and . > 0 and (. == floor))' "${receipt_files[0]}") || exit 1
  const_count=$(jq -er '.claimed_constant_count | select(type == "number" and . > 0 and (. == floor))' "${receipt_files[0]}") || exit 1
  total_batches=$(jq -er '.total_batches | select(type == "number" and . > 0 and (. == floor))' "${receipt_files[0]}") || exit 1
  env_digest16="${env_digest:0:16}"
  last_line=$(tail -n 1 "$report")
  expected_line="regula: sharded proof verdict: pass (${expected_k}/${expected_k} shards, env ${env_digest16}), which says nothing about what ran during the build"
  if [[ "$vs_rc" != 0 || "$last_line" != "$expected_line" ]]; then
    echo "ci-packages: verify_shards failed (exit ${vs_rc}, last line: ${last_line})" >&2
    exit 1
  fi

  if [[ -n "$summary_out" ]]; then
    local sum_dir
    sum_dir=$(dirname -- "$summary_out")
    mkdir -p -- "$sum_dir"
    jq -n \
      --arg profile "$expected_profile" \
      --argjson shard_count "$expected_k" \
      --arg commit_sha "$expected_sha" \
      --arg env_digest16 "$env_digest16" \
      --argjson claimed_module_count "$mod_count" \
      --argjson claimed_constant_count "$const_count" \
      --argjson total_batches "$total_batches" \
      --argjson max_duration_s "$max_dur" \
      --argjson max_provision_s "$max_prov" \
      '{
        profile: $profile,
        shard_count: $shard_count,
        commit_sha: $commit_sha,
        env_digest16: $env_digest16,
        claimed_module_count: $claimed_module_count,
        claimed_constant_count: $claimed_constant_count,
        total_batches: $total_batches,
        max_duration_s: $max_duration_s,
        max_provision_s: $max_provision_s
      }' > "$summary_out"
  fi
}

read_pinned_lean_version() {
  local out_var="$1" raw
  if [[ -L 'lean/lean-toolchain' || ! -f 'lean/lean-toolchain' ]]; then
    echo 'ci-packages: missing or non-regular lean/lean-toolchain' >&2
    return 1
  fi
  raw=$(<lean/lean-toolchain)
  raw="${raw%$'\r'}"
  if [[ ! "$raw" =~ ^leanprover/lean4:v([0-9]+\.[0-9]+\.[0-9]+(-rc[0-9]+)?)$ ]]; then
    echo "ci-packages: unsupported lean/lean-toolchain: $raw" >&2
    return 1
  fi
  printf -v "$out_var" '%s' "${BASH_REMATCH[1]}"
}

read_olean_header_version() {
  local olean_file="$1" out_ver="$2"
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
}

cmd_write_local_regula_receipt() {
  if (( $# != 4 )); then
    usage
    exit 2
  fi
  require_tools jq grep || exit 1
  local out_json commit_sha run_id log_file lean_version='' pkg pkg_real mode expected
  out_json=$(resolve_caller_path "$1")
  commit_sha="$2"
  run_id="$3"
  log_file=$(resolve_caller_path "$4")

  [[ "$commit_sha" =~ ^[0-9a-f]{40}$ ]] || { echo "ci-packages: invalid commit_sha: $commit_sha" >&2; exit 1; }
  [[ -n "$run_id" && "$run_id" != *[$'\r\n']* ]] || { echo "ci-packages: invalid run_id" >&2; exit 1; }
  if [[ -L "$log_file" || ! -f "$log_file" ]]; then
    echo "ci-packages: missing or non-regular Regula log file: $log_file" >&2
    exit 1
  fi
  if [[ -L "$out_json" || ( -e "$out_json" && ! -f "$out_json" ) ]]; then
    echo "ci-packages: refusing non-regular local Regula receipt destination: $out_json" >&2
    exit 1
  fi
  read_pinned_lean_version lean_version || exit 1

  ensure_scratch
  local pkg_list_file="$scratch_dir/local-regula.pkgs"
  local entries_ndjson="$scratch_dir/local-regula.entries.ndjson"
  : > "$entries_ndjson"
  list_present_local_packages > "$pkg_list_file" || exit 1

  while IFS= read -r pkg; do
    [[ -n "$pkg" ]] || continue
    pkg_real=$(cd "packages/${pkg}" && pwd -P) || exit 1
    if [[ "$pkg" == 'acorn-contracts-exec' ]]; then
      mode='full'
      expected="regula: full verdict: pass, under the hypotheses H1 to H5 and the trusted base of its specification, at Lean ${lean_version}, on ${pkg_real}"
    else
      mode='proof'
      expected="regula: proof verdict: pass, which says nothing about what ran during the build, on ${pkg_real}"
    fi
    if ! grep -Fxq "$expected" "$log_file"; then
      echo "ci-packages: missing expected local-package Regula verdict for packages/${pkg} (${mode}): ${expected}" >&2
      exit 1
    fi
    jq -cn \
      --arg pkg "$pkg" \
      --arg mode "$mode" \
      --arg verdict_line "$expected" \
      '{ package: $pkg, mode: $mode, verdict_line: $verdict_line }' >> "$entries_ndjson"
  done < "$pkg_list_file"

  local out_dir
  out_dir=$(dirname -- "$out_json")
  mkdir -p -- "$out_dir"
  jq -s \
    --arg commit_sha "$commit_sha" \
    --arg run_id "$run_id" \
    --arg lean_version "$lean_version" \
    '{
      schema_version: 1,
      commit_sha: $commit_sha,
      run_id: $run_id,
      lean_version: $lean_version,
      packages: .
    }' "$entries_ndjson" > "$out_json"
}

cmd_verify_local_regula_receipt() {
  if (( $# != 3 )); then
    usage
    exit 2
  fi
  require_tools jq || exit 1
  local expected_sha expected_run_id receipt_json lean_version='' pkg mode expected_prefix expected_suffix
  expected_sha="$1"
  expected_run_id="$2"
  receipt_json=$(resolve_caller_path "$3")

  [[ "$expected_sha" =~ ^[0-9a-f]{40}$ ]] || { echo "ci-packages: invalid expected_commit_sha: $expected_sha" >&2; exit 1; }
  [[ -n "$expected_run_id" && "$expected_run_id" != *[$'\r\n']* ]] || { echo "ci-packages: invalid expected_run_id" >&2; exit 1; }
  if [[ -L "$receipt_json" || ! -f "$receipt_json" || ! -s "$receipt_json" ]]; then
    echo "ci-packages: missing, empty, or non-regular local Regula receipt: $receipt_json" >&2
    exit 1
  fi
  read_pinned_lean_version lean_version || exit 1

  ensure_scratch
  local pkg_list_file="$scratch_dir/verify-local-regula.pkgs"
  local expected_ndjson="$scratch_dir/verify-local-regula.expected.ndjson"
  local expected_json="$scratch_dir/verify-local-regula.expected.json"
  : > "$expected_ndjson"
  list_present_local_packages > "$pkg_list_file" || exit 1

  local summary_items='' pkg_count=0
  while IFS= read -r pkg; do
    [[ -n "$pkg" ]] || continue
    pkg_count=$((pkg_count + 1))
    if [[ "$pkg" == 'acorn-contracts-exec' ]]; then
      mode='full'
      expected_prefix="regula: full verdict: pass, under the hypotheses H1 to H5 and the trusted base of its specification, at Lean ${lean_version}, on /"
    else
      mode='proof'
      expected_prefix='regula: proof verdict: pass, which says nothing about what ran during the build, on /'
    fi
    expected_suffix="/packages/${pkg}"
    jq -cn \
      --arg pkg "$pkg" \
      --arg mode "$mode" \
      --arg pfx "$expected_prefix" \
      --arg sfx "$expected_suffix" \
      '{ package: $pkg, mode: $mode, prefix: $pfx, suffix: $sfx }' >> "$expected_ndjson"
    summary_items="${summary_items:+${summary_items}, }${pkg}=${mode}"
  done < "$pkg_list_file"
  jq -s '.' "$expected_ndjson" > "$expected_json"

  if ! jq -se --argjson expected_pkgs "$pkg_count" --stream '
    [ .[] | select(length == 2) ] as $all_leaves |
    [ $all_leaves[] | select((.[0] | length) == 1) | .[0][0] ] as $top_scalars |
    [ $all_leaves[] | select((.[0] | length) == 3 and .[0][0] == "packages") | [.[0][1], .[0][2]] ] as $pkg_fields |
    if $expected_pkgs == 0 then
      ($all_leaves | length) == 5 and
      ($top_scalars | length) == 5 and
      (($top_scalars | unique) | length) == 5
    else
      ($all_leaves | length) == (4 + ($expected_pkgs * 3)) and
      ($top_scalars | length) == 4 and
      (($top_scalars | unique) | length) == 4 and
      ($pkg_fields | length) == ($expected_pkgs * 3) and
      (($pkg_fields | unique) | length) == ($expected_pkgs * 3)
    end
  ' "$receipt_json" >/dev/null; then
    echo 'ci-packages: local Regula receipt has duplicate or unexpected JSON key structure' >&2
    exit 1
  fi

  if ! jq -e \
    --arg commit_sha "$expected_sha" \
    --arg run_id "$expected_run_id" \
    --arg lean_version "$lean_version" \
    --slurpfile expected_wrap "$expected_json" '
      . as $root |
      ($expected_wrap[0]) as $expected |
      ($root | type) == "object" and
      ($root | keys | sort) == ["commit_sha", "lean_version", "packages", "run_id", "schema_version"] and
      $root.schema_version == 1 and
      $root.commit_sha == $commit_sha and
      $root.run_id == $run_id and
      $root.lean_version == $lean_version and
      ($root.packages | type == "array" and length == ($expected | length)) and
      ([range(0; ($expected | length))] | all(. as $i |
        ($root.packages[$i] | type == "object" and (keys | sort) == ["mode", "package", "verdict_line"]) and
        $root.packages[$i].package == $expected[$i].package and
        $root.packages[$i].mode == $expected[$i].mode and
        ($root.packages[$i].verdict_line | type == "string" and
          (test("[\\r\\n]") | not) and
          startswith($expected[$i].prefix) and
          endswith($expected[$i].suffix) and
          (length > (($expected[$i].prefix | length) + ($expected[$i].suffix | length))))
      ))
    ' "$receipt_json" >/dev/null; then
    echo 'ci-packages: local-package Regula receipt failed fail-closed inventory or commit/run binding verification' >&2
    exit 1
  fi
  echo "regula: local packages verdict: pass (${pkg_count} package(s): ${summary_items:-none})"
}

cmd_write_no_comments_receipt() {
  if (( $# != 11 )); then
    usage
    exit 2
  fi
  require_tools jq awk || exit 1
  local out_json commit_sha base_ref merge_base_sha run_id shard_idx shard_count nc_ver dur_s stdout_file prov_s
  out_json=$(resolve_caller_path "$1")
  commit_sha="$2"
  base_ref="$3"
  merge_base_sha="$4"
  run_id="$5"
  shard_idx="$6"
  shard_count="$7"
  nc_ver="$8"
  dur_s="$9"
  stdout_file=$(resolve_caller_path "${10}")
  prov_s="${11}"

  [[ "$commit_sha" =~ ^[0-9a-f]{40}$ ]] || { echo "ci-packages: invalid commit_sha: $commit_sha" >&2; exit 1; }
  [[ -n "$base_ref" && "$base_ref" != *[$'\r\n']* ]] || { echo "ci-packages: invalid base_ref" >&2; exit 1; }
  [[ "$merge_base_sha" =~ ^[0-9a-f]{40}$ ]] || { echo "ci-packages: invalid merge_base_sha: $merge_base_sha" >&2; exit 1; }
  [[ -n "$run_id" && "$run_id" != *[$'\r\n']* ]] || { echo "ci-packages: invalid run_id" >&2; exit 1; }
  check_strict_pos_int_range "$shard_count" 1 1024 || { echo "ci-packages: invalid shard_count: $shard_count" >&2; exit 1; }
  if ! check_strict_nonneg_int "$shard_idx" 6 || (( shard_idx >= shard_count )); then
    echo "ci-packages: invalid shard_index: $shard_idx/$shard_count" >&2
    exit 1
  fi
  [[ "$nc_ver" =~ ^v[0-9]+\.[0-9]+\.[0-9]+$ ]] || { echo "ci-packages: invalid nc_version: $nc_ver" >&2; exit 1; }
  check_strict_nonneg_int "$dur_s" 9 || { echo "ci-packages: invalid duration_s: $dur_s" >&2; exit 1; }
  check_strict_nonneg_int "$prov_s" 9 || { echo "ci-packages: invalid provision_s: $prov_s" >&2; exit 1; }
  if [[ -L "$stdout_file" || ! -f "$stdout_file" ]]; then
    echo "ci-packages: missing or non-regular no-comments stdout file: $stdout_file" >&2
    exit 1
  fi
  if [[ -L "$out_json" || ( -e "$out_json" && ! -f "$out_json" ) ]]; then
    echo "ci-packages: refusing non-regular no-comments receipt destination: $out_json" >&2
    exit 1
  fi

  local line='' extra='' line_count=0
  while IFS= read -r extra || [[ -n "$extra" ]]; do
    line_count=$((line_count + 1))
    if (( line_count == 1 )); then
      line="$extra"
    fi
  done < "$stdout_file"
  if (( line_count != 1 )) || [[ "$line" == *$'\r'* ]]; then
    echo "ci-packages: expected exactly 1 stdout line from no-comments shard, got ${line_count}" >&2
    exit 1
  fi

  local re='^ok: shard (0|[1-9][0-9]*)/([1-9][0-9]*): (0|[1-9][0-9]*)/([1-9][0-9]*) file\(s\) checked \((0|[1-9][0-9]*) excluded\), (0|[1-9][0-9]*) comment\(s\), (0|[1-9][0-9]*) line\(s\), merge-base ([0-9a-f]{12})$'
  if [[ ! "$line" =~ $re ]]; then
    echo "ci-packages: unexpected no-comments shard stdout: $line" >&2
    exit 1
  fi
  local p_idx="${BASH_REMATCH[1]}"
  local p_cnt="${BASH_REMATCH[2]}"
  local p_shard_checked="${BASH_REMATCH[3]}"
  local p_total_checked="${BASH_REMATCH[4]}"
  local p_excluded="${BASH_REMATCH[5]}"
  local p_comments="${BASH_REMATCH[6]}"
  local p_lines="${BASH_REMATCH[7]}"
  local p_short="${BASH_REMATCH[8]}"
  local expected_short="${merge_base_sha:0:12}"

  if [[ "$p_idx" != "$shard_idx" || "$p_cnt" != "$shard_count" ]]; then
    echo "ci-packages: no-comments shard stdout index ${p_idx}/${p_cnt} disagrees with expected ${shard_idx}/${shard_count}" >&2
    exit 1
  fi
  if [[ "$p_short" != "$expected_short" ]]; then
    echo "ci-packages: no-comments shard merge-base ${p_short} disagrees with expected ${expected_short}" >&2
    exit 1
  fi
  if [[ "$p_comments" != '0' || "$p_lines" != '0' ]]; then
    echo "ci-packages: no-comments shard reported non-zero comments/lines (${p_comments} comments, ${p_lines} lines)" >&2
    exit 1
  fi
  local expected_shard_checked
  expected_shard_checked=$(expected_mod_shard_count "$shard_idx" "$shard_count" "$p_total_checked")
  if [[ "$p_shard_checked" != "$expected_shard_checked" ]]; then
    echo "ci-packages: no-comments shard ${shard_idx}/${shard_count} checked count ${p_shard_checked} disagrees with modular partition ${expected_shard_checked} of ${p_total_checked}" >&2
    exit 1
  fi

  local out_dir
  out_dir=$(dirname -- "$out_json")
  mkdir -p -- "$out_dir"
  jq -n \
    --arg nc_ver "$nc_ver" \
    --arg commit_sha "$commit_sha" \
    --arg base_ref "$base_ref" \
    --arg merge_base_sha "$merge_base_sha" \
    --arg merge_base_short "$p_short" \
    --arg run_id "$run_id" \
    --argjson shard_index "$shard_idx" \
    --argjson shard_count "$shard_count" \
    --argjson shard_checked "$p_shard_checked" \
    --argjson total_checked "$p_total_checked" \
    --argjson excluded "$p_excluded" \
    --argjson comments "$p_comments" \
    --argjson lines "$p_lines" \
    --arg stdout_line "$line" \
    --argjson duration_s "$dur_s" \
    --argjson provision_s "$prov_s" \
    '{
      schema_version: 1,
      no_comments_version: $nc_ver,
      commit_sha: $commit_sha,
      base_ref: $base_ref,
      merge_base_sha: $merge_base_sha,
      merge_base_short: $merge_base_short,
      run_id: $run_id,
      shard_index: $shard_index,
      shard_count: $shard_count,
      shard_checked: $shard_checked,
      total_checked: $total_checked,
      excluded: $excluded,
      comments: $comments,
      lines: $lines,
      stdout: $stdout_line,
      duration_s: $duration_s,
      provision_s: $provision_s
    }' > "$out_json"
}

cmd_verify_no_comments_shards() {
  if (( $# != 6 && $# != 8 )); then
    usage
    exit 2
  fi
  require_tools jq find sort sed cmp || exit 1
  local expected_k expected_sha expected_merge_base expected_nc_ver expected_run_id receipt_dir summary_out=''
  expected_k="$1"
  expected_sha="$2"
  expected_merge_base="$3"
  expected_nc_ver="$4"
  expected_run_id="$5"
  receipt_dir=$(resolve_caller_path "$6")
  if (( $# == 8 )); then
    if [[ "$7" != '--summary-out' ]]; then
      usage
      exit 2
    fi
    summary_out=$(resolve_caller_path "$8")
  fi

  check_strict_pos_int_range "$expected_k" 1 1024 || { echo "ci-packages: invalid expected_K: $expected_k" >&2; exit 1; }
  [[ "$expected_sha" =~ ^[0-9a-f]{40}$ ]] || { echo "ci-packages: invalid expected_commit_sha: $expected_sha" >&2; exit 1; }
  [[ "$expected_merge_base" =~ ^[0-9a-f]{40}$ ]] || { echo "ci-packages: invalid expected_merge_base: $expected_merge_base" >&2; exit 1; }
  [[ "$expected_nc_ver" =~ ^v[0-9]+\.[0-9]+\.[0-9]+$ ]] || { echo "ci-packages: invalid expected_nc_version: $expected_nc_ver" >&2; exit 1; }
  [[ -n "$expected_run_id" && "$expected_run_id" != *[$'\r\n']* ]] || { echo "ci-packages: invalid expected_run_id" >&2; exit 1; }
  if [[ -L "$receipt_dir" || ! -d "$receipt_dir" ]]; then
    echo "ci-packages: no-comments receipt directory missing or non-directory: $receipt_dir" >&2
    exit 1
  fi

  ensure_scratch
  local bad_entry=''
  bad_entry=$(find "$receipt_dir" -mindepth 1 \( -type l -o ! -type f \) -print | head -n 1)
  if [[ -n "$bad_entry" ]]; then
    echo "ci-packages: refusing non-regular or nested entry in no-comments receipt dir: $bad_entry" >&2
    exit 1
  fi

  local actual_list="$scratch_dir/nc.actual.files"
  local expected_list="$scratch_dir/nc.expected.files"
  (cd "$receipt_dir" && find . -mindepth 1 -maxdepth 1 -type f -print | sed 's|^\./||' | LC_ALL=C sort) > "$actual_list"
  : > "$expected_list"
  local s
  local -a receipt_files=()
  for (( s = 0; s < expected_k; s++ )); do
    printf 'no-comments-shard-%d.json\n' "$s" >> "$expected_list"
    receipt_files+=("${receipt_dir}/no-comments-shard-${s}.json")
  done
  LC_ALL=C sort -o "$expected_list" "$expected_list"
  if ! cmp -s "$expected_list" "$actual_list"; then
    echo "ci-packages: no-comments receipt directory inventory mismatch (expected exact 0..$((expected_k - 1)) receipts)" >&2
    diff -u "$expected_list" "$actual_list" >&2 || true
    exit 1
  fi

  for (( s = 0; s < expected_k; s++ )); do
    if ! check_json_unique_keys "${receipt_files[$s]}" 17; then
      echo "ci-packages: no-comments shard ${s} receipt JSON has duplicate or unexpected key count" >&2
      exit 1
    fi
  done

  local expected_short="${expected_merge_base:0:12}"
  local verified_json="$scratch_dir/nc.verified.json"
  if ! jq -se \
    --argjson K "$expected_k" \
    --arg commit_sha "$expected_sha" \
    --arg merge_base_sha "$expected_merge_base" \
    --arg merge_base_short "$expected_short" \
    --arg nc_ver "$expected_nc_ver" \
    --arg run_id "$expected_run_id" '
      def expected_keys: [
        "base_ref", "comments", "commit_sha", "duration_s", "excluded", "lines",
        "merge_base_sha", "merge_base_short", "no_comments_version", "provision_s", "run_id",
        "schema_version", "shard_checked", "shard_count", "shard_index",
        "stdout", "total_checked"
      ];
      def is_nonneg_int: (type == "number" and . >= 0 and (. == floor));
      def is_pos_int: (type == "number" and . > 0 and (. == floor));
      def expected_slice($s; $K; $tot):
        if $s < $tot then (((($tot - 1 - $s) / $K) | floor) + 1) else 0 end;
      def expected_stdout($r):
        "ok: shard \($r.shard_index)/\($r.shard_count): \($r.shard_checked)/\($r.total_checked) file(s) checked (\($r.excluded) excluded), \($r.comments) comment(s), \($r.lines) line(s), merge-base \($r.merge_base_short)";
      select(
        type == "array" and
        length == $K and
        all(.[];
          type == "object" and
          (keys | sort) == expected_keys and
          .schema_version == 1 and
          .no_comments_version == $nc_ver and
          .commit_sha == $commit_sha and
          (.base_ref | type == "string" and length > 0) and
          .merge_base_sha == $merge_base_sha and
          .merge_base_short == $merge_base_short and
          .run_id == $run_id and
          .shard_count == $K and
          (.shard_index | is_nonneg_int and . < $K) and
          (.shard_checked | is_nonneg_int) and
          (.total_checked | is_pos_int) and
          (.excluded | is_nonneg_int) and
          .comments == 0 and
          .lines == 0 and
          (.duration_s | is_nonneg_int) and
          (.provision_s | is_nonneg_int) and
          .shard_checked == expected_slice(.shard_index; $K; .total_checked) and
          .stdout == expected_stdout(.)
        ) and
        ([.[].shard_index] | sort) == [range(0; $K)] and
        ([.[].total_checked] | unique | length) == 1 and
        ([.[].excluded] | unique | length) == 1 and
        ([.[].base_ref] | unique | length) == 1 and
        ([.[].shard_checked] | add) == .[0].total_checked
      ) |
      {
        no_comments_version: $nc_ver,
        shard_count: $K,
        commit_sha: $commit_sha,
        merge_base_short: $merge_base_short,
        total_checked: .[0].total_checked,
        sum_shard_checked: ([.[].shard_checked] | add),
        excluded: .[0].excluded,
        comments: 0,
        lines: 0,
        max_duration_s: ([.[].duration_s] | max),
        max_provision_s: ([.[].provision_s] | max)
      }
    ' "${receipt_files[@]}" > "$verified_json"; then
    echo 'ci-packages: no-comments shard receipts failed fail-closed completeness or binding verification' >&2
    exit 1
  fi

  local total_checked sum_checked excluded max_dur
  total_checked=$(jq -er '.total_checked' "$verified_json") || exit 1
  sum_checked=$(jq -er '.sum_shard_checked' "$verified_json") || exit 1
  excluded=$(jq -er '.excluded' "$verified_json") || exit 1
  max_dur=$(jq -er '.max_duration_s' "$verified_json") || exit 1
  if [[ "$sum_checked" != "$total_checked" ]]; then
    echo "ci-packages: no-comments sum(shard_checked)=$sum_checked != total_checked=$total_checked" >&2
    exit 1
  fi

  echo "no-comments: sharded check verdict: pass (${expected_k}/${expected_k} shards, ${sum_checked}/${total_checked} file(s) checked, ${excluded} excluded, 0 comment(s), 0 line(s), merge-base ${expected_short}, max shard ${max_dur}s)"
  if [[ -n "$summary_out" ]]; then
    local sum_dir
    sum_dir=$(dirname -- "$summary_out")
    mkdir -p -- "$sum_dir"
    cp -- "$verified_json" "$summary_out"
  fi
}

resolve_gnu_timeout() {
  local out_var="$1" candidate='' ver=''
  for candidate in gtimeout timeout; do
    if command -v "$candidate" >/dev/null 2>&1; then
      ver=$("$candidate" --version 2>/dev/null || true)
      if [[ "$ver" == *'GNU coreutils'* ]]; then
        printf -v "$out_var" '%s' "$candidate"
        return 0
      fi
    fi
  done
  echo 'ci-packages: GNU coreutils timeout (timeout or gtimeout) is required' >&2
  return 1
}

validate_github_repo_slug() {
  local slug="$1"
  [[ "$slug" =~ ^[A-Za-z0-9]([A-Za-z0-9-]{0,37}[A-Za-z0-9])?/[A-Za-z0-9._-]{1,100}$ ]] &&
    [[ "$slug" != *'..'* ]]
}

validate_run_artifact_name() {
  local name="$1"
  [[ -n "$name" && ${#name} -le 128 && "$name" =~ ^[A-Za-z0-9._-]+$ && "$name" != '.' && "$name" != '..' && "$name" != *'..'* ]]
}

extract_verified_artifact_zip() {
  local zip_file="$1" work_dir="$2" stage_dir="$3" max_bytes="$4"
  if [[ -L "$zip_file" || ! -f "$zip_file" ]]; then
    echo "ci-packages: invalid artifact zip file: $zip_file" >&2
    return 1
  fi
  if [[ -L "$work_dir" || ! -d "$work_dir" || -L "$stage_dir" || ! -d "$stage_dir" ]]; then
    echo 'ci-packages: invalid work or staging directory for zip extraction' >&2
    return 1
  fi

  # Verify archive CRC-32 integrity and reject encrypted archives without reading stdin.
  if ! unzip -t -qq -P '' -- "$zip_file" </dev/null >/dev/null 2>&1; then
    echo "ci-packages: artifact zip failed CRC-32 or encryption check: $zip_file" >&2
    return 1
  fi

  local totals_line='' expected_entries='' expected_uncomp=''
  totals_line=$(unzip -Z -t -- "$zip_file" </dev/null) || {
    echo "ci-packages: failed to inspect artifact zip totals: $zip_file" >&2
    return 1
  }
  if [[ "$totals_line" =~ ^([1-9][0-9]*)\ files?,\ ([0-9]+)\ bytes\ uncompressed, ]]; then
    expected_entries="${BASH_REMATCH[1]}"
    expected_uncomp="${BASH_REMATCH[2]}"
  else
    echo "ci-packages: unexpected or empty artifact zip totals: $totals_line" >&2
    return 1
  fi
  if (( expected_uncomp > max_bytes )); then
    echo "ci-packages: artifact zip uncompressed size (${expected_uncomp}) exceeds ${max_bytes} byte limit" >&2
    return 1
  fi

  local meta_list="${work_dir}/zip-meta.txt"
  local path_list="${work_dir}/zip-paths.txt"
  local sorted_paths="${work_dir}/zip-paths.sorted"
  unzip -Z -s -T -- "$zip_file" </dev/null > "$meta_list" || {
    echo "ci-packages: failed to list artifact zip metadata: $zip_file" >&2
    return 1
  }
  unzip -Z -1 -- "$zip_file" </dev/null > "$path_list" || {
    echo "ci-packages: failed to list artifact zip paths: $zip_file" >&2
    return 1
  }

  local path_lines=''
  path_lines=$(wc -l < "$path_list" | awk '{print $1}')
  if [[ "$path_lines" != "$expected_entries" ]]; then
    echo "ci-packages: artifact zip path count (${path_lines}) disagrees with entry count (${expected_entries})" >&2
    return 1
  fi

  # Audit every entry line in `unzip -Z -s -T` before extracting: enforce regular
  # file/directory modes (rejecting symlinks/FIFOs/devices), unencrypted flags,
  # safe relative paths, and summed uncompressed size <= max_bytes.
  if ! awk -v exp_entries="$expected_entries" -v max_b="$max_bytes" '
    BEGIN { seen = 0; sum_b = 0 }
    NR == 1 {
      if ($0 !~ /^Archive:[ \t]+/) exit 1
      next
    }
    NR == 2 {
      if ($0 !~ /^Zip file size:[ \t]+[0-9]+ bytes, number of entries:[ \t]+[0-9]+$/) exit 1
      next
    }
    NR > 2 && NR <= (2 + exp_entries) {
      if (NF != 8) exit 1
      mode = $1
      bytes = $4
      flags = $5
      stamp = $7
      path = $8
      if (mode !~ /^[-d]/) exit 1
      if (bytes !~ /^[0-9]+$/) exit 1
      if (flags !~ /^[tb][xlX-]$/) exit 1
      if (stamp !~ /^[0-9]{8}\.[0-9]{6}$/) exit 1
      if (path !~ /^[A-Za-z0-9._-]+(\/[A-Za-z0-9._-]+)*\/?$/) exit 1
      sum_b += bytes
      if (sum_b > max_b) exit 1
      seen += 1
      next
    }
    NR == (3 + exp_entries) {
      if ($0 !~ /^[1-9][0-9]* files?, [0-9]+ bytes uncompressed,/) exit 1
      next
    }
    { exit 1 }
    END {
      if (seen != exp_entries || NR != (3 + exp_entries)) exit 1
    }
  ' "$meta_list"; then
    echo "ci-packages: artifact zip failed pre-extraction mode/flag/path audit: $zip_file" >&2
    return 1
  fi

  local entry='' clean='' seg=''
  local -a parts=()
  while IFS= read -r entry; do
    if [[ ! "$entry" =~ ^[A-Za-z0-9._-]+(/[A-Za-z0-9._-]+)*/?$ ]]; then
      echo "ci-packages: refusing unsafe artifact zip path: $entry" >&2
      return 1
    fi
    clean="${entry%/}"
    if [[ -z "$clean" ]]; then
      echo "ci-packages: refusing empty artifact zip path: $entry" >&2
      return 1
    fi
    IFS='/' read -r -a parts <<< "$clean"
    for seg in "${parts[@]}"; do
      if [[ -z "$seg" || "$seg" == '.' || "$seg" == '..' ]]; then
        echo "ci-packages: refusing traversal segment in artifact zip path: $entry" >&2
        return 1
      fi
    done
  done < "$path_list"

  LC_ALL=C sort "$path_list" > "$sorted_paths"
  if [[ -n "$(uniq -d "$sorted_paths")" ]]; then
    echo "ci-packages: refusing duplicate entries in artifact zip: $zip_file" >&2
    return 1
  fi

  local extract_tmp="${work_dir}/unzip-stage"
  rm -rf -- "$extract_tmp"
  mkdir -p -- "$extract_tmp"
  chmod 700 "$extract_tmp"

  if ! unzip -q -n -P '' -- "$zip_file" -d "$extract_tmp" </dev/null; then
    echo "ci-packages: unzip extraction failed for artifact zip: $zip_file" >&2
    rm -rf -- "$extract_tmp"
    return 1
  fi

  # Post-extraction fail-closed filesystem audit: zero symlinks or special files.
  local bad_entry=''
  bad_entry=$(find "$extract_tmp" -mindepth 1 \( -type l -o \( ! -type f -a ! -type d \) \) -print | head -n 1)
  if [[ -n "$bad_entry" ]]; then
    echo "ci-packages: refusing symlink or special file extracted from zip: $bad_entry" >&2
    rm -rf -- "$extract_tmp"
    return 1
  fi

  local file_count=0 rel='' target='' target_parent=''
  while IFS= read -r -d '' entry; do
    rel="${entry#./}"
    [[ -n "$rel" && "$rel" != '.' ]] || continue
    if [[ ! "$rel" =~ ^[A-Za-z0-9._-]+(/[A-Za-z0-9._-]+)*$ ]]; then
      echo "ci-packages: refusing unexpected extracted file path: $rel" >&2
      rm -rf -- "$extract_tmp"
      return 1
    fi
    target="${stage_dir}/${rel}"
    if [[ -L "$target" || -e "$target" ]]; then
      echo "ci-packages: refusing duplicate or clobbering extracted file: $rel" >&2
      rm -rf -- "$extract_tmp"
      return 1
    fi
    target_parent=$(dirname -- "$target")
    mkdir -p -- "$target_parent"
    mv -- "${extract_tmp}/${rel}" "$target"
    file_count=$((file_count + 1))
  done < <(cd "$extract_tmp" && find . -mindepth 1 -type f -print0 | LC_ALL=C sort -z)

  rm -rf -- "$extract_tmp" "$meta_list" "$path_list" "$sorted_paths"
  if (( file_count == 0 )); then
    echo "ci-packages: refusing empty artifact zip (0 regular files): $zip_file" >&2
    return 1
  fi
  printf '%d\n' "$file_count"
}

cmd_download_run_artifact_once() {
  if (( $# < 7 )); then
    echo 'ci-packages: internal _download-run-artifact-once requires at least 7 arguments' >&2
    exit 2
  fi
  require_tools curl jq openssl awk unzip find sort uniq wc mkdir rm mv || exit 1

  local repo="$1" run_id="$2" work_dir="$3" stage_dir="$4" auth_cfg="$5" attempt_timeout="$6"
  shift 6
  local -a names=("$@")

  if ! validate_github_repo_slug "$repo"; then
    echo "ci-packages: invalid GitHub repository slug: $repo" >&2
    exit 1
  fi
  if [[ ! "$run_id" =~ ^[1-9][0-9]{0,19}$ ]]; then
    echo "ci-packages: invalid GitHub workflow run_id: $run_id" >&2
    exit 1
  fi
  if [[ -L "$work_dir" || ! -d "$work_dir" ]]; then
    echo "ci-packages: invalid attempt work directory: $work_dir" >&2
    exit 1
  fi
  if [[ -L "$stage_dir" || ! -d "$stage_dir" ]]; then
    echo "ci-packages: invalid attempt stage directory: $stage_dir" >&2
    exit 1
  fi
  if [[ -L "$auth_cfg" || ! -f "$auth_cfg" ]]; then
    echo 'ci-packages: invalid curl auth config file' >&2
    exit 1
  fi
  check_strict_pos_int_range "$attempt_timeout" 5 300 || {
    echo "ci-packages: invalid attempt_timeout: $attempt_timeout" >&2
    exit 1
  }

  local attempt_start="$SECONDS"
  local connect_timeout=10
  if (( attempt_timeout < connect_timeout )); then
    connect_timeout="$attempt_timeout"
  fi
  local meta_max_time=20
  if (( attempt_timeout < meta_max_time )); then
    meta_max_time="$attempt_timeout"
  fi
  local speed_time=15
  if (( attempt_timeout < speed_time )); then
    speed_time="$attempt_timeout"
  fi

  local idx=0 art_name list_url meta_json http_code curl_rc total_count selected_json
  local artifact_id expected_digest expected_size zip_api_url hdr_file loc_lines loc_count blob_url line
  local zip_file actual_digest zip_size extracted_files
  local remaining cur_meta_max_time cur_connect_timeout verify_headroom blob_max_time speed_limit cur_speed_time

  for art_name in "${names[@]}"; do
    idx=$((idx + 1))
    if ! validate_run_artifact_name "$art_name"; then
      echo "ci-packages: invalid artifact name: $art_name" >&2
      exit 1
    fi

    meta_json="${work_dir}/meta-${idx}.json"
    hdr_file="${work_dir}/redirect-${idx}.hdr"
    zip_file="${work_dir}/artifact-${idx}.zip"
    rm -f -- "$meta_json" "$hdr_file" "$zip_file"

    remaining=$((attempt_timeout - (SECONDS - attempt_start)))
    if (( remaining <= 0 )); then
      echo "ci-packages: attempt timeout (${attempt_timeout}s) exhausted before metadata query for artifact '${art_name}'" >&2
      exit 124
    fi
    cur_meta_max_time="$meta_max_time"
    if (( remaining < cur_meta_max_time )); then
      cur_meta_max_time="$remaining"
    fi
    cur_connect_timeout="$connect_timeout"
    if (( cur_meta_max_time < cur_connect_timeout )); then
      cur_connect_timeout="$cur_meta_max_time"
    fi

    list_url="https://api.github.com/repos/${repo}/actions/runs/${run_id}/artifacts?name=${art_name}&per_page=100"
    curl_rc=0
    http_code=$(curl --silent --show-error --proto '=https' --tlsv1.2 \
      --connect-timeout "$cur_connect_timeout" --max-time "$cur_meta_max_time" \
      --header 'Accept: application/vnd.github+json' \
      --header 'X-GitHub-Api-Version: 2022-11-28' \
      --config "$auth_cfg" \
      --output "$meta_json" -w '%{http_code}' "$list_url") || curl_rc=$?
    if [[ "$curl_rc" != 0 ]]; then
      echo "ci-packages: metadata query failed for artifact '${art_name}' in run ${run_id} (curl exit ${curl_rc})" >&2
      exit "$curl_rc"
    fi
    if [[ "$http_code" != '200' ]]; then
      if [[ "$http_code" == '403' ]]; then
        echo "ci-packages: metadata query for artifact '${art_name}' in run ${run_id} returned HTTP 403 (verify job permissions include actions: read)" >&2
      else
        echo "ci-packages: metadata query for artifact '${art_name}' in run ${run_id} returned HTTP ${http_code}" >&2
      fi
      exit 1
    fi

    total_count=$(jq -er '.total_count | select(type == "number" and . >= 0 and (. == floor))' "$meta_json") || {
      echo "ci-packages: malformed artifact metadata response for '${art_name}'" >&2
      exit 1
    }
    if (( total_count > 100 )); then
      echo "ci-packages: refusing truncated artifact list for '${art_name}' (total_count=${total_count} > 100)" >&2
      exit 1
    fi

    # Select the newest non-expired artifact bound to this exact run_id and name
    # so multi-attempt workflow reruns never resolve an earlier attempt's artifact.
    selected_json=$(jq -ce --arg name "$art_name" --arg run_id "$run_id" '
      [ .artifacts[]? | select(.name == $name and .expired == false and ((.workflow_run.id | tostring) == $run_id)) ]
      | if length == 0 then empty else (sort_by([.created_at, .id]) | last) end
    ' "$meta_json") || {
      echo "ci-packages: no non-expired artifact named '${art_name}' found in run ${run_id}" >&2
      exit 1
    }

    artifact_id=$(printf '%s\n' "$selected_json" | jq -er '.id | tostring') || exit 1
    expected_digest=$(printf '%s\n' "$selected_json" | jq -er '.digest // empty') || exit 1
    expected_size=$(printf '%s\n' "$selected_json" | jq -er '.size_in_bytes | select(type == "number" and . > 0 and (. == floor))') || exit 1

    if [[ ! "$artifact_id" =~ ^[1-9][0-9]{0,19}$ ]]; then
      echo "ci-packages: invalid artifact id for '${art_name}': ${artifact_id}" >&2
      exit 1
    fi
    if [[ ! "$expected_digest" =~ ^sha256:[0-9a-f]{64}$ ]]; then
      echo "ci-packages: missing or malformed artifact digest for '${art_name}' (id=${artifact_id}): '${expected_digest}'" >&2
      exit 1
    fi
    if [[ ! "$expected_size" =~ ^[1-9][0-9]{0,17}$ ]]; then
      echo "ci-packages: invalid artifact size for '${art_name}' (id=${artifact_id}): '${expected_size}'" >&2
      exit 1
    fi
    if (( expected_size > MONOLITHIC_MAX_BYTES )); then
      echo "ci-packages: refusing oversized artifact '${art_name}' (${expected_size} > ${MONOLITHIC_MAX_BYTES} bytes)" >&2
      exit 1
    fi

    remaining=$((attempt_timeout - (SECONDS - attempt_start)))
    if (( remaining <= 0 )); then
      echo "ci-packages: attempt timeout (${attempt_timeout}s) exhausted before redirect request for artifact '${art_name}' (id=${artifact_id})" >&2
      exit 124
    fi
    cur_meta_max_time="$meta_max_time"
    if (( remaining < cur_meta_max_time )); then
      cur_meta_max_time="$remaining"
    fi
    cur_connect_timeout="$connect_timeout"
    if (( cur_meta_max_time < cur_connect_timeout )); then
      cur_connect_timeout="$cur_meta_max_time"
    fi

    # Request the signed redirect from api.github.com WITHOUT following it so the
    # GitHub bearer token is never transmitted to Azure Blob Storage.
    zip_api_url="https://api.github.com/repos/${repo}/actions/artifacts/${artifact_id}/zip"
    curl_rc=0
    http_code=$(curl --silent --show-error --proto '=https' --tlsv1.2 \
      --connect-timeout "$cur_connect_timeout" --max-time "$cur_meta_max_time" \
      --header 'Accept: application/vnd.github+json' \
      --header 'X-GitHub-Api-Version: 2022-11-28' \
      --config "$auth_cfg" \
      --dump-header "$hdr_file" \
      --output /dev/null -w '%{http_code}' "$zip_api_url") || curl_rc=$?
    if [[ "$curl_rc" != 0 ]]; then
      echo "ci-packages: redirect request failed for artifact '${art_name}' (id=${artifact_id}, curl exit ${curl_rc})" >&2
      exit "$curl_rc"
    fi
    if [[ "$http_code" != '302' ]]; then
      if [[ "$http_code" == '403' ]]; then
        echo "ci-packages: redirect request for artifact '${art_name}' (id=${artifact_id}) returned HTTP 403 (verify job permissions include actions: read)" >&2
      else
        echo "ci-packages: redirect request for artifact '${art_name}' (id=${artifact_id}) returned HTTP ${http_code} (expected 302)" >&2
      fi
      exit 1
    fi

    loc_lines=$(awk '
      {
        line = $0
        sub(/\r$/, "", line)
        if (tolower(line) ~ /^location:[ \t]+/) {
          sub(/^[^:]+:[ \t]+/, "", line)
          print line
        }
      }
    ' "$hdr_file")
    loc_count=0
    blob_url=''
    while IFS= read -r line; do
      [[ -n "$line" ]] || continue
      loc_count=$((loc_count + 1))
      blob_url="$line"
    done <<< "$loc_lines"
    if [[ "$loc_count" != 1 || ! "$blob_url" =~ ^https://[^[:cntrl:][:space:]]+$ ]]; then
      echo "ci-packages: invalid redirect Location header for artifact '${art_name}' (id=${artifact_id}, count=${loc_count})" >&2
      exit 1
    fi

    # Separate fast stall detection from total transfer+verification wall time:
    # keep < 10 MiB receipt transfers at 1 KiB/s, tighten >= 10 MiB archives to
    # 256 KiB/s so dead/crawling sockets abort within 15 s, and reserve explicit
    # headroom inside attempt_timeout for SHA-256 verification and zip extraction
    # so a transfer finishing near its cap is not killed mid-unzip.
    if (( expected_size >= LARGE_ARTIFACT_MIN_BYTES )); then
      speed_limit="$LARGE_ARTIFACT_SPEED_LIMIT_BPS"
      verify_headroom=$((attempt_timeout / 6))
      if (( verify_headroom > 15 )); then
        verify_headroom=15
      elif (( verify_headroom < 1 )); then
        verify_headroom=1
      fi
    else
      speed_limit="$SMALL_ARTIFACT_SPEED_LIMIT_BPS"
      verify_headroom=2
      if (( attempt_timeout <= 6 )); then
        verify_headroom=1
      fi
    fi

    remaining=$((attempt_timeout - (SECONDS - attempt_start)))
    blob_max_time=$((remaining - verify_headroom))
    if (( blob_max_time <= 0 )); then
      echo "ci-packages: insufficient remaining attempt time (${remaining}s <= ${verify_headroom}s verify headroom) before blob transfer for artifact '${art_name}' (id=${artifact_id})" >&2
      exit 124
    fi
    cur_connect_timeout="$connect_timeout"
    if (( blob_max_time < cur_connect_timeout )); then
      cur_connect_timeout="$blob_max_time"
    fi
    cur_speed_time="$speed_time"
    if (( blob_max_time < cur_speed_time )); then
      cur_speed_time="$blob_max_time"
    fi

    # Download directly from the signed HTTPS blob URL with zero auth headers and
    # strict connect, stall (--speed-limit/--speed-time), and bounded transfer caps.
    curl_rc=0
    curl --fail --silent --show-error --globoff --proto '=https' --tlsv1.2 \
      --connect-timeout "$cur_connect_timeout" --max-time "$blob_max_time" \
      --speed-limit "$speed_limit" --speed-time "$cur_speed_time" \
      --output "$zip_file" "$blob_url" || curl_rc=$?
    if [[ "$curl_rc" != 0 ]]; then
      echo "ci-packages: blob transfer failed for artifact '${art_name}' (id=${artifact_id}, expected_bytes=${expected_size}, max_time=${blob_max_time}s, speed_limit=${speed_limit}B/s, curl exit ${curl_rc})" >&2
      exit "$curl_rc"
    fi

    zip_size=$(file_size_bytes "$zip_file") || exit 1
    actual_digest="sha256:$(sha256_file "$zip_file")"
    if [[ "$actual_digest" != "$expected_digest" ]]; then
      echo "ci-packages: digest mismatch for artifact '${art_name}' (id=${artifact_id}, expected ${expected_digest}, got ${actual_digest})" >&2
      exit 1
    fi

    extracted_files=$(extract_verified_artifact_zip "$zip_file" "$work_dir" "$stage_dir" "$MONOLITHIC_MAX_BYTES") || exit 1
    rm -f -- "$meta_json" "$hdr_file" "$zip_file"
    echo "ci-packages: downloaded artifact ${art_name} (id=${artifact_id}, bytes=${zip_size}, files=${extracted_files}, digest=${expected_digest})"
  done
}

cmd_download_run_artifact() {
  local repo='' run_id='' dest_arg='' attempt_timeout='' attempts='3'
  local -a names=()
  while (( $# > 0 )); do
    case "$1" in
      --repo)
        (( $# >= 2 )) || { usage; exit 2; }
        repo="$2"
        shift 2 ;;
      --run-id)
        (( $# >= 2 )) || { usage; exit 2; }
        run_id="$2"
        shift 2 ;;
      --dest)
        (( $# >= 2 )) || { usage; exit 2; }
        dest_arg="$2"
        shift 2 ;;
      --attempt-timeout)
        (( $# >= 2 )) || { usage; exit 2; }
        attempt_timeout="$2"
        shift 2 ;;
      --attempts)
        (( $# >= 2 )) || { usage; exit 2; }
        attempts="$2"
        shift 2 ;;
      --name)
        (( $# >= 2 )) || { usage; exit 2; }
        names+=("$2")
        shift 2 ;;
      *)
        usage
        exit 2 ;;
    esac
  done

  if [[ -z "$repo" || -z "$run_id" || -z "$dest_arg" || -z "$attempt_timeout" || ${#names[@]} -eq 0 ]]; then
    usage
    exit 2
  fi
  if ! validate_github_repo_slug "$repo"; then
    echo "ci-packages: invalid GitHub repository slug: $repo" >&2
    exit 1
  fi
  if [[ ! "$run_id" =~ ^[1-9][0-9]{0,19}$ ]]; then
    echo "ci-packages: invalid GitHub workflow run_id: $run_id" >&2
    exit 1
  fi
  check_strict_pos_int_range "$attempt_timeout" 5 300 || {
    echo "ci-packages: invalid --attempt-timeout (expected 5..300): $attempt_timeout" >&2
    exit 1
  }
  check_strict_pos_int_range "$attempts" 1 5 || {
    echo "ci-packages: invalid --attempts (expected 1..5): $attempts" >&2
    exit 1
  }

  local i j
  for (( i = 0; i < ${#names[@]}; i++ )); do
    if ! validate_run_artifact_name "${names[$i]}"; then
      echo "ci-packages: invalid artifact name: ${names[$i]}" >&2
      exit 1
    fi
    for (( j = 0; j < i; j++ )); do
      if [[ "${names[$i]}" == "${names[$j]}" ]]; then
        echo "ci-packages: duplicate --name argument: ${names[$i]}" >&2
        exit 1
      fi
    done
  done

  require_tools curl jq openssl awk unzip find sort uniq wc mkdir rm mv sleep || exit 1
  local timeout_cmd=''
  resolve_gnu_timeout timeout_cmd || exit 1

  local gh_token="${GH_TOKEN:-${GITHUB_TOKEN:-}}"
  if [[ -z "$gh_token" ]]; then
    echo 'ci-packages: GH_TOKEN or GITHUB_TOKEN is required for download-run-artifact' >&2
    exit 1
  fi
  if [[ ! "$gh_token" =~ ^[^[:cntrl:][:space:]\"\\]+$ ]]; then
    echo 'ci-packages: invalid characters in GH_TOKEN/GITHUB_TOKEN' >&2
    exit 1
  fi

  if [[ "$dest_arg" == *[$'\r\n']* ]]; then
    echo 'ci-packages: invalid destination path' >&2
    exit 1
  fi
  local dest=''
  dest=$(resolve_caller_path "$dest_arg")
  while [[ "$dest" == */ && "$dest" != '/' ]]; do
    dest="${dest%/}"
  done
  if [[ -z "$dest" || "$dest" == '/' || "$dest" == '.' || "$dest" == '..' ]]; then
    echo "ci-packages: refusing unsafe artifact destination: $dest" >&2
    exit 1
  fi
  if [[ -L "$dest" || ( -e "$dest" && ! -d "$dest" ) ]]; then
    echo "ci-packages: refusing symlinked or non-directory artifact destination: $dest" >&2
    exit 1
  fi

  local dest_parent=''
  dest_parent=$(dirname -- "$dest")
  mkdir -p -- "$dest_parent"
  if [[ ! -d "$dest_parent" ]]; then
    echo "ci-packages: failed to create parent directory for artifact destination: $dest_parent" >&2
    exit 1
  fi

  ensure_scratch
  local auth_cfg="$scratch_dir/gh-artifact-auth.cfg"
  (
    umask 077
    printf 'header = "Authorization: Bearer %s"\n' "$gh_token" > "$auth_cfg"
  )
  unset gh_token GH_TOKEN GITHUB_TOKEN

  local dl_root=''
  dl_root=$(mktemp -d "${dest_parent}/.ci-artifact-dl.XXXXXX")
  chmod 700 "$dl_root"
  extra_cleanup_dir="$dl_root"

  rm -rf -- "$dest"

  local attempt rc=1 attempt_work='' attempt_stage=''
  for (( attempt = 1; attempt <= attempts; attempt++ )); do
    attempt_work="${dl_root}/attempt-${attempt}.work"
    attempt_stage="${dl_root}/attempt-${attempt}.stage"
    rm -rf -- "$attempt_work" "$attempt_stage" "$dest"
    mkdir -p -- "$attempt_work" "$attempt_stage"
    chmod 700 "$attempt_work"

    rc=0
    "$timeout_cmd" --kill-after=10s "${attempt_timeout}s" \
      "$repo_root/scripts/ci-packages.sh" _download-run-artifact-once \
      "$repo" "$run_id" "$attempt_work" "$attempt_stage" "$auth_cfg" "$attempt_timeout" \
      "${names[@]}" || rc=$?

    rm -rf -- "$attempt_work"
    if [[ "$rc" == 0 ]]; then
      if [[ -L "$dest" || -e "$dest" ]]; then
        echo "ci-packages: unexpected existing destination before atomic move: $dest" >&2
        rm -rf -- "$attempt_stage"
        exit 1
      fi
      mv -- "$attempt_stage" "$dest"
      rm -rf -- "$dl_root"
      extra_cleanup_dir=''
      return 0
    fi

    rm -rf -- "$attempt_stage" "$dest"
    if (( attempt < attempts )); then
      if [[ "$rc" == 124 || "$rc" == 137 ]]; then
        echo "ci-packages: download-run-artifact timed out after ${attempt_timeout}s (attempt ${attempt}/${attempts}, exit ${rc}); wiping partial state and retrying" >&2
      else
        echo "ci-packages: download-run-artifact failed (attempt ${attempt}/${attempts}, exit ${rc}); wiping partial state and retrying" >&2
      fi
      sleep $((attempt * 2))
    fi
  done

  echo "::error::ci-packages: download-run-artifact failed after ${attempts} attempt(s) for run ${run_id} (last exit ${rc}): ${names[*]}" >&2
  exit "$rc"
}

cmd="${1:-}"
if [[ -z "$cmd" ]]; then
  usage
  exit 2
fi
shift

case "$cmd" in
  compute-dirty-cone) cmd_compute_dirty_cone "$@" ;;
  compute-provenance-exclusions) cmd_compute_provenance_exclusions "$@" ;;
  warm-single-stage-max-excluded) cmd_warm_single_stage_max_excluded "$@" ;;
  main-base-max-ancestors) cmd_main_base_max_ancestors "$@" ;;
  mathlib-cone-key) cmd_mathlib_cone_key "$@" ;;
  materialize-deps) cmd_materialize_deps "$@" ;;
  restore-mathlib-cone) cmd_restore_mathlib_cone "$@" ;;
  restore-tool-builds) cmd_restore_tool_builds "$@" ;;
  restore-ci-deps) cmd_restore_ci_deps "$@" ;;
  restore-main-base) cmd_restore_main_base "$@" ;;
  restore-verify-shards) cmd_restore_verify_shards "$@" ;;
  provision-no-comments) cmd_provision_no_comments "$@" ;;
  pack-phase1-build) cmd_pack_phase1_build "$@" ;;
  unpack-phase1-build) cmd_unpack_phase1_build "$@" ;;
  pack-phase1-tools) cmd_pack_phase1_tools "$@" ;;
  unpack-phase1-tools) cmd_unpack_phase1_tools "$@" ;;
  pack-phase1-dep-libs) cmd_pack_phase1_dep_libs "$@" ;;
  unpack-phase1-dep-libs) cmd_unpack_phase1_dep_libs "$@" ;;
  write-regula-shard-meta) cmd_write_regula_shard_meta "$@" ;;
  verify-regula-shards) cmd_verify_regula_shards "$@" ;;
  write-local-regula-receipt) cmd_write_local_regula_receipt "$@" ;;
  verify-local-regula-receipt) cmd_verify_local_regula_receipt "$@" ;;
  write-no-comments-receipt) cmd_write_no_comments_receipt "$@" ;;
  verify-no-comments-shards) cmd_verify_no_comments_shards "$@" ;;
  download-run-artifact) cmd_download_run_artifact "$@" ;;
  _download-run-artifact-once) cmd_download_run_artifact_once "$@" ;;
  check-tag) cmd_check_tag "$@" ;;
  verify-tag) cmd_verify_tag "$@" ;;
  pack-mathlib-cone) cmd_pack_mathlib_cone "$@" ;;
  pack-main-base) cmd_pack_main_base "$@" ;;
  push-oci) cmd_push_oci "$@" ;;
  *)
    usage
    exit 2 ;;
esac
