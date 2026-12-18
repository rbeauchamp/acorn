#!/bin/bash
# Read-only Trusted Verifier Inversion harness for external Acorn candidates (Fork F8(a)).
# Stages only regular candidate .lean source files strictly under the closed AcornCandidate
# namespace into an isolated temporary Git workspace built on Acorn's pinned toolchain, manifest,
# Lake configuration, and float flags; refuses symlinks, hidden/non-Lean artifacts, and any
# module outside AcornCandidate, then parses every staged candidate file with Lean's trusted
# parser enforcing a closed allowlist (zero comments, Lean 4 module header, non-meta/non-all
# allowed import prefixes, allowed top-level commands, allowed attributes, and forbidden syntax
# atoms/identifiers) before running `lake build --offline --no-cache --wfail` and Regula's exact
# `lake lint` proof-verdict check over the candidate default target.
#
# Explicit TCB note (docs/verification.md#regula-audit): Regula's proof verdict establishes
# kernel soundness and allowed-axiom conformance only for a project that places no file or code
# aimed at the checker or toolchain. Pre-build source admission in this harness restricts
# candidate files to AcornCandidate and enforces a closed Lean.Parser allowlist before invoking
# Lake, while full isolation against hostile elaborator code remains within Regula's documented
# project-trust boundary and requires an OS sandbox for untrusted submissions.
set -euo pipefail

usage() {
  cat <<'EOF'
Usage: scripts/verify-candidate.sh --candidate-dir <dir>
       scripts/verify-candidate.sh --help

Read-only Trusted Verifier Inversion harness for candidate Acorn Lean packages.
  --candidate-dir <dir>   Real directory containing candidate .lean modules under AcornCandidate (read-only).
  --help                  Show this message and exit.
EOF
}

fail() {
  echo "verify-candidate: $1" >&2
  exit 1
}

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

candidate_dir=""
while (( $# > 0 )); do
  case "$1" in
    --candidate-dir)
      (( $# >= 2 )) || fail "--candidate-dir requires a directory argument"
      candidate_dir="$2"
      shift 2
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
while [[ "$candidate_dir" != "/" && "$candidate_dir" == */ ]]; do
  candidate_dir="${candidate_dir%/}"
done
[[ ! -L "$candidate_dir" && -d "$candidate_dir" ]] ||
  fail "candidate directory must be a real non-symlink directory: $candidate_dir"

repo_root=$(cd -- "$(dirname -- "$0")/.." && pwd -P)
real_candidate=$(cd -- "$candidate_dir" && pwd -P)
case "$real_candidate" in
  "$repo_root"|"$repo_root"/*)
    fail "candidate directory must reside outside the trusted Acorn checkout: $real_candidate"
    ;;
esac

admit_tracked_helper "$repo_root" 1 ||
  fail "scripts/tracked-files.sh failed pre-execution Git admission"
"$repo_root/scripts/tracked-files.sh" admit-file --clean "$repo_root" \
  scripts/tracked-files.sh scripts/verify-candidate.sh scripts/regula.sh \
  lean/lakefile.lean lean/lake-manifest.json lean/lean-toolchain
local_workspace_pkgs=(acorn-contracts-exec acorn-contracts-verif acorn-worlds acorn-primitives acorn-agent-v2)
for pkg in "${local_workspace_pkgs[@]}"; do
  if [[ -d "$repo_root/packages/$pkg" && ! -L "$repo_root/packages/$pkg" ]]; then
    "$repo_root/scripts/tracked-files.sh" admit-file --clean "$repo_root" \
      "packages/$pkg/lakefile.toml" "packages/$pkg/lake-manifest.json" "packages/$pkg/lean-toolchain"
  fi
done
"$repo_root/scripts/tracked-files.sh" sync-config --clean --for-regula --admit-manifest "$repo_root"

[[ -d "$repo_root/lean/.lake/packages" && ! -L "$repo_root/lean/.lake/packages" ]] ||
  fail "trusted lean/.lake/packages is absent; provision the Acorn checkout before verifying candidates"

dir_re='^AcornCandidate(/[A-Z][A-Za-z0-9_]*)*$'
file_re='^AcornCandidate(/[A-Z][A-Za-z0-9_]*)*\.lean$'
candidate_files=()
candidate_modules=()
while IFS= read -r -d '' rel_entry; do
  rel="${rel_entry#./}"
  [[ -n "$rel" && "$rel" != "." ]] || continue
  [[ "$rel" != *$'\n'* && "$rel" != *$'\r'* ]] ||
    fail "refusing newline in candidate path: $rel"
  full="$real_candidate/$rel"
  [[ ! -L "$full" ]] || fail "refusing symlink in candidate directory: $rel"
  if [[ -d "$full" ]]; then
    base="${rel##*/}"
    [[ "$base" != .* ]] || fail "refusing hidden directory in candidate tree: $rel"
    [[ "$rel" =~ $dir_re ]] ||
      fail "candidate directory must lie strictly under AcornCandidate: $rel"
    continue
  fi
  [[ -f "$full" ]] || fail "refusing non-regular entry in candidate tree: $rel"
  base="${rel##*/}"
  [[ "$base" != .* ]] || fail "refusing hidden file in candidate tree: $rel"
  [[ "$rel" == *.lean ]] || fail "refusing non-Lean file in candidate tree: $rel"
  [[ "$rel" =~ $file_re ]] ||
    fail "candidate file must lie strictly under AcornCandidate with PascalCase components: $rel"
  mod_name="${rel%.lean}"
  mod_name="${mod_name//\//.}"
  candidate_files+=("$rel")
  candidate_modules+=("$mod_name")
done < <(cd "$real_candidate" && find . -mindepth 1 -print0)

(( ${#candidate_files[@]} > 0 )) || fail "no .lean files found in candidate directory: $real_candidate"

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
if [[ -d "$repo_root/packages" && ! -L "$repo_root/packages" ]]; then
  while IFS= read -r -d '' tracked; do
    mkdir -p "$work/$(dirname "$tracked")"
    cp -p "$repo_root/$tracked" "$work/$tracked"
  done < <(git --no-optional-locks -C "$repo_root" -c core.quotePath=false ls-files -z -- packages)
fi

staged_candidate_files=()
for rel in "${candidate_files[@]}"; do
  dest="$work_lean/$rel"
  [[ ! -e "$dest" ]] || fail "candidate file collides with trusted Lean file: $rel"
  mkdir -p "$(dirname "$dest")"
  cp -p "$real_candidate/$rel" "$dest"
  staged_candidate_files+=("$dest")
done

cat > "$work/check_candidate.lean" <<'EOF'
import Lean.Parser.Attr
import Lean.Parser.Module
import Lean.Parser.Command
import Lean.Parser.Term
import Lean.Elab.Import

open Lean Parser Elab

def nameEq : Name → Name → Bool
  | .anonymous, .anonymous => true
  | .str p1 s1, .str p2 s2 => s1 == s2 && nameEq p1 p2
  | .num p1 n1, .num p2 n2 => n1 == n2 && nameEq p1 p2
  | _, _ => false

def nameIsPrefixOf (p : Name) : Name → Bool
  | .anonymous => nameEq p .anonymous
  | .str parent s => nameEq p (.str parent s) || nameIsPrefixOf p parent
  | .num parent k => nameEq p (.num parent k) || nameIsPrefixOf p parent

def hasDecisionsSegment (n : Name) : Bool :=
  n.components.any (fun part => nameEq part `Decisions)

def acornCompositionRoots : List Name :=
  [`Acorn, `Acorn.SwiftTdDriver, `Acorn.FeatureDriver, `Acorn.WorldDriver,
    `Acorn.ControlDriver, `Acorn.TemporalDriver, `Acorn.AgentDriver]

def importAllowed (mod : Name) : Bool :=
  if nameIsPrefixOf `Init mod then true
  else if nameIsPrefixOf `AcornCandidate mod then true
  else if nameIsPrefixOf `AcornContracts mod then
    !nameEq `AcornContracts mod && !hasDecisionsSegment mod
  else if nameIsPrefixOf `AcornWorlds mod then
    !nameEq `AcornWorlds mod &&
      !nameIsPrefixOf `AcornWorlds.CertificateDriver mod &&
      !hasDecisionsSegment mod
  else if nameIsPrefixOf `AcornPrimitives mod then
    !nameEq `AcornPrimitives mod && !hasDecisionsSegment mod
  else if nameIsPrefixOf `AcornContractsVerif mod then
    !nameEq `AcornContractsVerif mod && !hasDecisionsSegment mod
  else if nameIsPrefixOf `Acorn mod then
    !acornCompositionRoots.any (nameEq · mod) &&
      !nameIsPrefixOf `Acorn.Host mod &&
      !nameIsPrefixOf `Acorn.Handcrafted mod &&
      !hasDecisionsSegment mod
  else if nameIsPrefixOf `AcornVerif mod then
    !nameEq `AcornVerif mod &&
      !nameIsPrefixOf `AcornVerif.ChallengeBoard mod &&
      !hasDecisionsSegment mod
  else if nameIsPrefixOf `Mathlib mod then
    !nameEq `Mathlib mod && !nameIsPrefixOf `Mathlib.Tactic mod
  else false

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
    nameEq kind ``Command.docComment ||
      nameEq kind ``Command.moduleDoc ||
      sourceInfoHasComment info ||
      syntaxListHasComment args.toList

def syntaxListHasComment : List Syntax → Bool
  | [] => false
  | child :: rest => syntaxHasComment child || syntaxListHasComment rest
end

def allowedAttributes : List Name :=
  [`simp, `inline, `noinline, `reducible, `irreducible, `expose, `no_expose]

def isAtomicIdent : Syntax → Bool
  | .ident _ _ (.str .anonymous s) _ => !s.isEmpty
  | _ => false

def isEmptyOptNode : Syntax → Bool
  | .node _ k args => nameEq k nullKind && args.isEmpty
  | _ => false

def admitAttribute (attr : Syntax) : Except String Unit :=
  match attr with
  | .node _ kind args =>
    if nameEq kind ``Attr.simple then
      match args.toList with
      | [.ident _ _ attributeName _, optArg] =>
        if !allowedAttributes.any (nameEq · attributeName) then
          .error s!"unreviewed attribute {attributeName}"
        else if !isEmptyOptNode optArg then
          .error s!"attribute arguments require review: {attributeName}"
        else
          .ok ()
      | _ => .error s!"malformed simple attribute syntax {kind}"
    else if nameEq kind ``Attr.specialize then
      match args.toList with
      | [.atom _ "specialize", .node _ specArgsKind specArgs] =>
        if !nameEq specArgsKind nullKind then
          .error "malformed specialize attribute arguments"
        else if specArgs.toList.all isAtomicIdent then
          .ok ()
        else
          .error "specialize attribute accepts only atomic identifier arguments"
      | _ => .error "malformed specialize attribute syntax"
    else
      .error s!"unreviewed attribute syntax {kind}"
  | _ => .error "malformed attribute syntax"

def admitAttributeInstance (attrInst : Syntax) : Except String Unit :=
  match attrInst with
  | .node _ _ args =>
    match args.toList with
    | [attrKind, attr] =>
      let isSpec := match attr with
        | .node _ k _ => nameEq k ``Attr.specialize
        | _ => false
      let specKindOk :=
        if !isSpec then true
        else match attrKind with
          | .node _ akKind akArgs =>
            nameEq akKind ``Term.attrKind &&
              match akArgs.toList with
              | [inner] => isEmptyOptNode inner
              | _ => false
          | _ => false
      if !specKindOk then
        .error "scoped or local specialize attribute is forbidden"
      else
        admitAttribute attr
    | _ => .error "malformed attribute instance syntax"
  | _ => .error "malformed attribute instance syntax"

def forbiddenWords : List String := [
  "unsafe", "partial", "meta", "axiom", "sorry", "admit",
  "native_decide", "run_tac", "run_elab", "by_elab", "extern",
  "implemented_by", "csimp", "simproc", "builtin_simproc", "elab",
  "macro", "initialize", "builtin_initialize", "_unsafe_rec",
  "partial_fixpoint", "dsimproc", "builtin_dsimproc",
  "command_elab", "term_elab", "tactic_elab",
  "IO", "BaseIO", "EIO",
  "include_str", "set_option", "idbg",
  "dbg_trace", "dbg_sleep", "dbg_stack",
  "dbgTrace", "dbgTraceVal", "dbgTraceIfShared", "dbgSleep", "dbgStackTrace",
  "bv_decide", "bv_decide?", "bv_check",
  "unsafeCast", "unsafeIO", "unsafeBaseIO", "ptrAddrUnsafe",
  "sorryAx", "ofReduceBool", "ofReduceNat", "trustCompiler"
]

def forbiddenSyntaxKinds : List Name := [
  `Lean.includeStr,
  `Lean.byElab,
  `Lean.Parser.Term.set_option,
  `Lean.Parser.Tactic.set_option,
  `Lean.Parser.Command.set_option,
  `Lean.Parser.Term.idbg,
  `Lean.Parser.Term.doIdbg,
  `Lean.Parser.Term.dbgTrace,
  `Lean.Parser.Term.doDbgTrace,
  `Lean.Parser.Tactic.dbgTrace,
  `Lean.Parser.Tactic.sleep,
  `Lean.Parser.Tactic.bvDecide,
  `Lean.Parser.Tactic.bvTrace,
  `Lean.Parser.Tactic.bvCheck,
  `Lean.Parser.Tactic.nativeDecide,
  `Lean.Parser.Tactic.runTac,
  `Lean.Parser.Term.unsafe,
  `Lean.Parser.Term.sorry,
  `Lean.Parser.Tactic.tacticSorry,
  `Lean.Parser.Tactic.tacticAdmit,
  `Lean.Parser.Term.elabToSyntax,
  `Lean.Parser.Term.doLetMetaExpr,
  `Lean.Parser.Term.logNamedErrorMacro,
  `Lean.Parser.Term.logNamedErrorAtMacro,
  `Lean.Parser.Term.logNamedWarningMacro,
  `Lean.Parser.Term.logNamedWarningAtMacro,
  `Lean.Parser.Term.throwNamedErrorMacro,
  `Lean.Parser.Term.throwNamedErrorAtMacro,
  `Lean.«termMacro.trace[_]_»
]

def reject (file : String) (reason : String) : IO Unit :=
  throw (IO.userError s!"verify-candidate ({file}): {reason}")

def isAllowedDecideConfigItem : Syntax → Bool
  | .node _ k #[.node _ ik #[_, .ident _ _ n _]] =>
    nameEq k `Lean.Parser.Tactic.configItem &&
      (nameEq ik `Lean.Parser.Tactic.posConfigItem ||
        nameEq ik `Lean.Parser.Tactic.negConfigItem) &&
      (nameEq n `revert || nameEq n `kernel)
  | _ => false

def admitDecideTactic (file : String) (children : Array Syntax) : IO Unit :=
  match children.toList with
  | [_, .node _ cfgKind #[.node _ itemsKind items]] =>
    if nameEq cfgKind `Lean.Parser.Tactic.optConfig &&
        nameEq itemsKind nullKind &&
        items.toList.all isAllowedDecideConfigItem then
      pure ()
    else
      reject file "forbidden decide tactic configuration"
  | _ => reject file "malformed decide tactic syntax"

partial def inspectSyntax (file : String) (stx : Syntax) : IO Unit := do
  let kind := stx.getKind
  if kind == `str || kind == `char then return
  if nameEq kind ``Command.docComment || nameEq kind ``Command.moduleDoc then
    reject file "comment syntax is forbidden"
  if forbiddenSyntaxKinds.any (nameEq · kind) then
    reject file s!"forbidden syntax kind {kind}"
  match stx with
  | .atom _ word =>
    if forbiddenWords.contains word then
      reject file s!"forbidden syntax capability {word}"
  | .ident _ _ name _ =>
    if name.components.any (fun part => !nameEq part `admit && forbiddenWords.contains part.toString) then
      reject file s!"forbidden syntax identifier {name}"
  | .node _ kind children =>
    if nameEq kind ``Term.attrInstance then
      match admitAttributeInstance stx with
      | .ok () => pure ()
      | .error reason => reject file reason
    if nameEq kind `Lean.Parser.Tactic.decide then
      admitDecideTactic file children
    for child in children do inspectSyntax file child
  | .missing => reject file "missing syntax node"

def allowedCommands : List Name := [
  ``Command.declaration, ``Command.namespace, ``Command.end,
  ``Command.section, ``Command.open, ``Command.variable, ``Command.eoi
]

partial def inspectCommand (file : String) (cmd : Syntax) : IO Unit := do
  let kind := cmd.getKind
  if nameEq kind ``Command.in then
    unless cmd.getArgs.size == 3 do
      reject file "unexpected scoped-command shape"
    inspectCommand file cmd[0]
    inspectCommand file cmd[2]
  else if nameEq kind ``Command.mutual then
    unless cmd.getArgs.size == 3 do
      reject file "unexpected mutual-command shape"
    for decl in cmd[1].getArgs do
      inspectCommand file decl
  else if allowedCommands.any (nameEq · kind) then
    inspectSyntax file cmd
  else
    reject file s!"unreviewed command {kind}"

def inspectFile (env : Environment) (file : String) : IO Unit := do
  let source ← IO.FS.readFile file
  let context := mkInputContext source file
  let (header, initial, initialMessages) ← parseHeader context
  if initialMessages.hasErrors then
    for msg in initialMessages.toList do IO.eprintln (← msg.toString)
    reject file "header parse failed"
  if syntaxHasComment header.raw then
    reject file "comment is forbidden in candidate source"
  unless HeaderSyntax.isModule header do
    reject file "candidate file must use Lean 4 module header"
  let rawImports := headerToImports header (includeInit := false)
  for imp in rawImports do
    if imp.isMeta then
      reject file s!"meta import is forbidden: {imp.module}"
    if imp.importAll then
      reject file s!"import all is forbidden: {imp.module}"
    unless importAllowed imp.module do
      reject file s!"disallowed import: {imp.module}"
  let mut state := initial
  let mut messages := initialMessages
  repeat
    let (cmd, next, log) := parseCommand context { env, options := {} } state messages
    if log.hasErrors then
      for msg in log.toList do IO.eprintln (← msg.toString)
      reject file "candidate source does not parse under the trusted parser"
    if syntaxHasComment cmd then
      reject file "comment is forbidden in candidate source"
    inspectCommand file cmd
    if cmd.isOfKind ``Command.eoi then break
    unless state.pos < next.pos do
      reject file "parser made no progress"
    state := next
    messages := log

unsafe def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "verify-candidate: missing candidate files for parser check"
    return 2
  try
    initSearchPath (← findSysroot)
    enableInitializersExecution
    let env ← importModules #[{ module := `Init }] {} (loadExts := true)
    for file in args do
      inspectFile env file
    return 0
  catch err =>
    IO.eprintln s!"{err}"
    return 1
EOF

(cd "$repo_root/lean" && \
  lean -DwarningAsError=true -DautoImplicit=false --run "$work/check_candidate.lean" \
    "${staged_candidate_files[@]}")
rm -f "$work/check_candidate.lean"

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
if [[ -d "$work/packages" ]]; then
  git -C "$work" add scripts/tracked-files.sh lean packages
else
  git -C "$work" add scripts/tracked-files.sh lean
fi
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

for pkg in "${local_workspace_pkgs[@]}"; do
  if [[ -d "$repo_root/packages/$pkg/.lake/build" && ! -L "$repo_root/packages/$pkg/.lake/build" && -d "$work/packages/$pkg" ]]; then
    mkdir -p "$work/packages/$pkg/.lake"
    if cp -Rc "$repo_root/packages/$pkg/.lake/build" "$work/packages/$pkg/.lake/build" 2>/dev/null; then
      :
    elif cp -a --reflink=auto "$repo_root/packages/$pkg/.lake/build" "$work/packages/$pkg/.lake/build" 2>/dev/null; then
      :
    else
      cp -Rp "$repo_root/packages/$pkg/.lake/build" "$work/packages/$pkg/.lake/build"
    fi
  fi
done

cd -- "$work_lean"
unset REGULA_FULL REGULA_PROOF REGULA_SHARD REGULA_RECEIPT_OUT
export LAKE_ARTIFACT_CACHE=false

echo "verify-candidate: building ${#candidate_modules[@]} candidate module(s) in isolated workspace $work_lean"
lake build --offline --no-cache --wfail

compiled_check_dir=$(mktemp -d "${TMPDIR:-/tmp}/acorn-verify-candidate-compiled.XXXXXX")
cleanup_paths+=("$compiled_check_dir")
cat > "$compiled_check_dir/check_compiled.lean" <<'EOF'
import Lean.Environment

open Lean

def nameEq : Name → Name → Bool
  | .anonymous, .anonymous => true
  | .str p1 s1, .str p2 s2 => s1 == s2 && nameEq p1 p2
  | .num p1 n1, .num p2 n2 => n1 == n2 && nameEq p1 p2
  | _, _ => false

def nameIsPrefixOf (p : Name) : Name → Bool
  | .anonymous => nameEq p .anonymous
  | .str parent s => nameEq p (.str parent s) || nameIsPrefixOf p parent
  | .num parent k => nameEq p (.num parent k) || nameIsPrefixOf p parent

def hasDecisionsSegment (n : Name) : Bool :=
  n.components.any (fun part => nameEq part `Decisions)

def acornCompositionRoots : List Name :=
  [`Acorn, `Acorn.SwiftTdDriver, `Acorn.FeatureDriver, `Acorn.WorldDriver,
    `Acorn.ControlDriver, `Acorn.TemporalDriver, `Acorn.AgentDriver]

def restrictedCapabilityModulePrefixes : List Name := [
  `Init.System,
  `Init.Util,
  `Init.Task,
  `Init.ShareCommon,
  `Init.Control.StateRef,
  `Init.Data.Random,
  `Init.Meta
]

def restrictedCapabilityNamePrefixes : List Name := [
  `IO,
  `BaseIO,
  `EIO,
  `System,
  `Task,
  `Internal,
  `Runtime,
  `ST,
  `EST,
  `StateRefT',
  `ShareCommon,
  `panic,
  `panicCore
]

def isRestrictedCapability (dependencyOwner dependency : Name) : Bool :=
  restrictedCapabilityModulePrefixes.any (nameIsPrefixOf · dependencyOwner) ||
    restrictedCapabilityNamePrefixes.any (nameIsPrefixOf · dependency)

def isDisallowedDependencyOwner (mod : Name) : Bool :=
  nameIsPrefixOf `AcornWorlds.CertificateDriver mod ||
    nameIsPrefixOf `AcornVerif.ChallengeBoard mod ||
    acornCompositionRoots.any (nameEq · mod) ||
    hasDecisionsSegment mod

def parseModuleName (s : String) : Name :=
  (s.splitOn ".").foldl Name.str .anonymous

def declarationOwner (env : Environment) (name : Name) : IO Name := do
  let some idx := env.constants.map₁.findConstModIdxCached? name
    | throw (IO.userError s!"verify-candidate: declaration {name} has no owning module")
  let some mod := env.header.modules[idx]?
    | throw (IO.userError s!"verify-candidate: declaration {name} has invalid module index")
  return mod.module

def checkDeps (env : Environment) (owner declName : Name)
    (roots : NameSet) : IO Unit := do
  let mut visited : NameSet := {}
  let mut pending : List Name := roots.toList
  while !pending.isEmpty do
    match pending with
    | [] => break
    | dep :: rest =>
      pending := rest
      if visited.contains dep then continue
      visited := visited.insert dep
      let depOwner ← declarationOwner env dep
      if isRestrictedCapability depOwner dep then
        throw (IO.userError
          s!"verify-candidate ({owner}): {declName} uses forbidden capability {dep} (owned by {depOwner})")
      if isDisallowedDependencyOwner depOwner then
        throw (IO.userError
          s!"verify-candidate ({owner}): {declName} references disallowed module {depOwner} via {dep}")
      if nameIsPrefixOf `Acorn.Host depOwner then
        if let some depInfo := env.find? dep then
          for next in depInfo.getUsedConstantsAsSet do
            if !visited.contains next then
              pending := next :: pending
          match depInfo with
          | .inductInfo iv =>
            for ctor in iv.ctors do
              if !visited.contains ctor && (env.find? ctor).isSome then
                pending := ctor :: pending
          | _ => pure ()

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "verify-candidate: missing candidate modules for compiled check"
    return 2
  try
    let mods := args.map parseModuleName
    initSearchPath (← findSysroot)
    let env ← importModules (mods.toArray.map fun m => { module := m, importAll := true }) {}
    for mod in mods do
      let some idx := env.getModuleIdx? mod
        | throw (IO.userError s!"verify-candidate: compiled module {mod} did not enter environment")
      let some mdata := env.header.moduleData[idx.toNat]?
        | throw (IO.userError s!"verify-candidate: missing module metadata for {mod}")
      for info in mdata.constants do
        checkDeps env mod info.name info.getUsedConstantsAsSet
    return 0
  catch err =>
    IO.eprintln s!"{err}"
    return 1
EOF
lake env lean -DwarningAsError=true -DautoImplicit=false --run \
  "$compiled_check_dir/check_compiled.lean" "${candidate_modules[@]}"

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
