#!/bin/bash
# Read-only Trusted Verifier Inversion harness for external Acorn candidates (Fork F8(a)).
# Stages only regular candidate .lean source files into an isolated temporary Git workspace built
# on Acorn's pinned toolchain, manifest, Lake configuration, and float flags; refuses symlinks,
# candidate build files (lakefile.*, lean-toolchain, .lake), non-Lean artifacts, reserved-namespace
# shadowing, comments, unreviewed import modifiers, and forbidden Lean metaprogramming tokens
# before running `lake build --offline --no-cache --wfail` and Regula's exact `lake lint`
# proof-verdict check over the candidate default target.
#
# Explicit TCB note (docs/verification.md#regula-audit): Regula's proof verdict establishes
# kernel soundness and allowed-axiom conformance only for a project that places no file or code
# aimed at the checker or toolchain. Pre-build source admission in this harness blocks candidate
# Lake/toolchain/override/shadowing files and rejects forbidden syntax atoms before invoking Lake,
# while full isolation against hostile elaborator code remains within Regula's documented
# project-trust boundary and requires an OS sandbox for untrusted submissions.
set -euo pipefail

usage() {
  cat <<'EOF'
Usage: scripts/verify-candidate.sh --candidate-dir <dir> [--module <RootModule>] [--keep-work]
       scripts/verify-candidate.sh --help

Read-only Trusted Verifier Inversion harness for candidate Acorn Lean packages.
  --candidate-dir <dir>   Real directory containing candidate .lean modules (read-only).
  --module <RootModule>   Optional candidate Lean module to build (default: all candidate .lean modules).
  --keep-work             Keep the isolated temporary verification directory on exit.
  --help                  Show this message and exit.
EOF
}

fail() {
  echo "verify-candidate: $1" >&2
  exit 1
}

cleanup_paths=()
keep_work=0
# Invoked by the EXIT trap; older ShellCheck does not trace trap callbacks.
# shellcheck disable=SC2317,SC2329
cleanup_temps() {
  local p
  if [[ "$keep_work" == 1 ]]; then
    return 0
  fi
  if (( ${#cleanup_paths[@]} > 0 )); then
    for p in "${cleanup_paths[@]}"; do
      [[ -n "$p" ]] && rm -rf "$p"
    done
  fi
}
trap cleanup_temps EXIT

candidate_dir=""
target_module=""
while (( $# > 0 )); do
  case "$1" in
    --candidate-dir)
      (( $# >= 2 )) || fail "--candidate-dir requires a directory argument"
      candidate_dir="$2"
      shift 2
      ;;
    --module)
      (( $# >= 2 )) || fail "--module requires a Lean module name"
      target_module="$2"
      shift 2
      ;;
    --keep-work)
      keep_work=1
      shift
      ;;
    --help|-h)
      usage
      exit 0
      ;;
    *)
      fail "unknown argument: $1 (try --help)"
      ;;
  esac
done

[[ -n "$candidate_dir" ]] || fail "missing required --candidate-dir <dir> (try --help)"
[[ ! -L "$candidate_dir" && -d "$candidate_dir" ]] ||
  fail "candidate directory must be a real non-symlink directory: $candidate_dir"
if [[ -n "$target_module" && ! "$target_module" =~ ^[A-Z][A-Za-z0-9_]*(\.[A-Z][A-Za-z0-9_]*)*$ ]]; then
  fail "invalid Lean module name: $target_module"
fi

repo_root=$(cd "$(dirname "$0")/.." && pwd -P)
real_candidate=$(cd "$candidate_dir" && pwd -P)
case "$real_candidate" in
  "$repo_root"|"$repo_root"/*)
    fail "candidate directory must reside outside the trusted Acorn checkout: $real_candidate"
    ;;
esac

"$repo_root/scripts/tracked-files.sh" admit-file --clean "$repo_root" \
  scripts/tracked-files.sh scripts/verify-candidate.sh scripts/regula.sh \
  lean/lakefile.lean lean/lake-manifest.json lean/lean-toolchain

[[ -d "$repo_root/lean/.lake/packages" && ! -L "$repo_root/lean/.lake/packages" ]] ||
  fail "trusted lean/.lake/packages is absent; provision the Acorn checkout before verifying candidates"

reserved_roots=(Acorn AcornVerif AcornTools AcornRung1Archive AcornDocument NativeApp Entry Bootstrap)
candidate_files=()
candidate_modules=()
while IFS= read -r -d '' rel_entry; do
  rel="${rel_entry#./}"
  [[ -n "$rel" && "$rel" != "." ]] || continue
  full="$real_candidate/$rel"
  [[ ! -L "$full" ]] || fail "refusing symlink in candidate directory: $rel"
  if [[ -d "$full" ]]; then
    base="${rel##*/}"
    [[ "$base" != .* ]] || fail "refusing hidden directory in candidate tree: $rel"
    continue
  fi
  [[ -f "$full" ]] || fail "refusing non-regular entry in candidate tree: $rel"
  base="${rel##*/}"
  [[ "$base" != .* ]] || fail "refusing hidden file in candidate tree: $rel"
  [[ "$rel" == *.lean ]] || fail "refusing non-Lean file in candidate tree: $rel"
  mod_name="${rel%.lean}"
  mod_name="${mod_name//\//.}"
  [[ "$mod_name" =~ ^[A-Z][A-Za-z0-9_]*(\.[A-Z][A-Za-z0-9_]*)*$ ]] ||
    fail "invalid Lean module path in candidate tree: $rel"
  top_stem="${mod_name%%.*}"
  for reserved in "${reserved_roots[@]}"; do
    [[ "$top_stem" != "$reserved" ]] ||
      fail "candidate module shadows trusted Acorn namespace '$reserved': $rel"
  done
  if grep -nE '(--|/-)' "$full" >/dev/null; then
    fail "candidate file violates Acorn zero-comment policy: $rel"
  fi
  if grep -nEw '(unsafe|partial|meta|axiom|sorry|native_decide|run_tac|run_elab|by_elab|extern|implemented_by|csimp|simproc|builtin_simproc|elab|macro|initialize|builtin_initialize|_unsafe_rec|set_option|syntax|notation|infix|infixl|infixr|prefix|postfix|declare_syntax_cat|register_simp_attr)' "$full" >/dev/null; then
    fail "candidate file contains forbidden metaprogramming/unsafe/syntax token: $rel"
  fi
  if grep -nE '(^|[^.A-Za-z0-9_])admit([^A-Za-z0-9_]|$)' "$full" >/dev/null; then
    fail "candidate file contains forbidden tactic atom 'admit': $rel"
  fi
  if grep -nE '^[[:space:]]*(public[[:space:]]+)?import[[:space:]]+(all[[:space:]]+|(AcornTools|AcornRung1Archive|Lean)(\.|[[:space:]]|$)|Mathlib([[:space:]]*$|\.Tactic([[:space:]]|$)))' "$full" >/dev/null; then
    fail "candidate file contains forbidden import target or modifier: $rel"
  fi
  candidate_files+=("$rel")
  candidate_modules+=("$mod_name")
done < <(cd "$real_candidate" && find . -mindepth 1 -print0)

(( ${#candidate_files[@]} > 0 )) || fail "no .lean files found in candidate directory: $real_candidate"

build_targets=()
if [[ -n "$target_module" ]]; then
  found=0
  for mod_name in "${candidate_modules[@]}"; do
    if [[ "$mod_name" == "$target_module" ]]; then
      found=1
      break
    fi
  done
  (( found == 1 )) || fail "requested --module $target_module not found in candidate files"
  build_targets=("$target_module")
else
  build_targets=("${candidate_modules[@]}")
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/acorn-verify-candidate.XXXXXX")
cleanup_paths+=("$work")
work=$(cd "$work" && pwd -P)
work_lean="$work/lean"
mkdir -p "$work_lean/.lake" "$work/scripts"

cp -p "$repo_root/scripts/tracked-files.sh" "$work/scripts/tracked-files.sh"
while IFS= read -r -d '' tracked; do
  mkdir -p "$work/$(dirname "$tracked")"
  cp -p "$repo_root/$tracked" "$work/$tracked"
done < <(git --no-optional-locks -C "$repo_root" -c core.quotePath=false ls-files -z -- lean)

for rel in "${candidate_files[@]}"; do
  dest="$work_lean/$rel"
  [[ ! -e "$dest" ]] || fail "candidate file collides with trusted Lean file: $rel"
  mkdir -p "$(dirname "$dest")"
  cp -p "$real_candidate/$rel" "$dest"
done

{
  printf '\n@[default_target]\nlean_lib «AcornCandidate» where\n  roots := #[]\n  globs := #['
  first_mod=1
  for mod_name in "${candidate_modules[@]}"; do
    if [[ "$first_mod" == 1 ]]; then
      first_mod=0
    else
      printf ', '
    fi
    printf 'Glob.one `%s' "$mod_name"
  done
  printf ']\n  moreLeancArgs := nativeFloatFlags\n'
} >> "$work_lean/lakefile.lean"

git -C "$work" init -q
git -C "$work" add scripts/tracked-files.sh lean
git -C "$work" -c commit.gpgsign=false -c user.name=acorn-verifier -c user.email=verifier@local \
  commit -q -m "chore: stage isolated candidate verification workspace"

if cp -Rc "$repo_root/lean/.lake/packages" "$work_lean/.lake/packages" 2>/dev/null; then
  :
elif cp -a --reflink=auto "$repo_root/lean/.lake/packages" "$work_lean/.lake/packages" 2>/dev/null; then
  :
else
  cp -Rp "$repo_root/lean/.lake/packages" "$work_lean/.lake/packages"
fi

if [[ -d "$repo_root/lean/.lake/build" && ! -L "$repo_root/lean/.lake/build" ]]; then
  if cp -Rc "$repo_root/lean/.lake/build" "$work_lean/.lake/build" 2>/dev/null; then
    :
  elif cp -a --reflink=auto "$repo_root/lean/.lake/build" "$work_lean/.lake/build" 2>/dev/null; then
    :
  else
    cp -Rp "$repo_root/lean/.lake/build" "$work_lean/.lake/build"
  fi
fi

cd "$work_lean"
unset REGULA_FULL REGULA_PROOF
export LAKE_ARTIFACT_CACHE=false

echo "verify-candidate: building ${#build_targets[@]} candidate module(s) in isolated workspace $work_lean"
lake build --offline --no-cache --wfail
lake build --offline --no-cache --wfail "${build_targets[@]}"

report=$(mktemp "${TMPDIR:-/tmp}/acorn-verify-candidate-lint.XXXXXX")
cleanup_paths+=("$report")
status=0
lake lint > "$report" || status=$?
cat "$report"
verdict=$(tail -n 1 "$report")
expected="regula: proof verdict: pass, which says nothing about what ran during the build, on $(pwd -P)"
if [[ "$status" != 0 || "$verdict" != "$expected" ]]; then
  fail "Regula lint exited $status with last line: $verdict"
fi

echo "verify-candidate: PASS (${#candidate_files[@]} candidate Lean file(s); TCB note: Regula proof verdict assumes no elaborator/toolchain attack outside pre-build source admission)"
