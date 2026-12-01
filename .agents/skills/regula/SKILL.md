---
name: regula
description: Regula v0.16.2 and the Regula audit of Acorn's merge gate, which obtains Regula's proof verdict. Use before writing or changing Lean definitions, theorems, proofs or lean/lakefile.lean, and when `lake lint` reports an RG rule ID or a verdict other than pass.
---

# Regula in Acorn

[Regula](https://github.com/rbeauchamp/regula) v0.16.2 is the audit of Lean builds that Acorn's merge gate runs. Its README and `specification/README.md` at the tag `v0.16.2` are its documentation; this skill states how Acorn uses it.

## The Regula audit

The merge gate runs `./scripts/regula.sh`, which obtains Regula's proof verdict by the route the release publishes: two commands in order on one build, each in `lean/` with no option of Lake's and with `REGULA_FULL` and `REGULA_PROOF` unset.

```sh
lake build --wfail
lake lint
```

`lake build --wfail` fails on any warning, `sorry` among them. `lake lint` reads the build, replays the claim's cone in Lean's kernel into an empty environment, and runs Regula's rules under the profile of the package's `lintDriverArgs`. The cone is each constant of a claimed module, every constant that one of them reaches through what each mentions as the kernel checks it, and the constants that the kernel builds into a term, and nothing else; an unsound proof in a dependency that the claim reaches fails it. `lake lint` exits 0 for `pass`, 1 for `fail` and 2 for `incomplete` (RG2001), and its last line names the verdict: a pass reads `regula: proof verdict: pass, which says nothing about what ran during the build, on <directory>`. The script passes only when `lake lint` exits 0 with that line naming the real path of `lean/`.

A pass means, as Regula states, that the proofs of the claimed modules are sound and use only axioms that the profile admits, and that Lean read each claimed file as a `module` file (RG1013), for a project that places no file or code aimed at the checker or the toolchain. Both commands run in Acorn's own Lake, so such a file or code could make them print a pass whatever the build holds. Acorn relies on that assumption about itself: it is part of Acorn's trusted base, and no check establishes it. Add no file or code meant to change what Lake, Lean's loader or Regula's checker does. Beyond RG1011's refusal of unexempted `@[implemented_by]`, `@[extern]`, `@[init]`/`@[builtin_init]` on claimed definitions, and foreign exported `@[csimp]` entries, and RG1012's refusal of claimed definitions whose values mention panic forms, a pass says nothing about what a compiled program runs, and nothing about whether a theorem states what was meant: review still reads each statement. Regula's full verdict needs no assumption about the project, and Acorn cannot get it: only a project with no dependency in its Lake configuration and no Mathlib in its imports can. `docs/verification.md` (section "Regula audit") states this for the documents.

## The claim and the profile

The hot claimed modules are the modules of the default targets of `lean/lakefile.lean` and every module of the package that their imports reach: the libraries `Acorn`, `AcornVerif`, `NativeApp`, `Bootstrap` and `AcornDocument`. Every active, non-deferred Acorn theorem lives in one of them, and so does every definition such a theorem is about. Viewer and deferred Microduck theorems live in the non-default host-app libraries `AcornViewer` and `AcornMicroduck`, claimed by `regula-host-apps` in `./scripts/verify-host-apps.sh`, while frozen Rung-1 theorems live in non-default `AcornRung1Archive` outside the claim (`docs/verification.md`, section "Regula audit"). A new Git-tracked source below `lean/Acorn`, `lean/AcornVerif` or `lean/NativeApp` is claimed by its owning library's tracked-module glob (hot default or host-app), and every claimed `.lean` file must start with `module` (RG1013).

`lake lint` imports the claimed modules into one environment, so only one of them can declare a top-level `main`: `Bootstrap`'s, which `lean --run` interprets. Each executable's root is a module of the library `Entry`, outside the claim, whose `main` applies the entry function of a claimed module (such as `Acorn.SwiftTdDriver.main`), passing `Entry.Forever.unbounded` (`lean/Entry/Forever.lean`) where an executable needs an unbounded `IO` loop capability. Put an executable's logic in the claimed module and keep its `Entry` root to that thin entry wiring. Tool code under `lean/AcornTools` is outside the claim, so it holds no theorem.

The profile is `standard-logical`, the one argument in `lintDriverArgs`: `propext`, `Quot.sound` and `Classical.choice`. Lean core's binary32 and binary64 operations, which the executing library uses, depend on `Classical.choice`.

## The rules

Each rule reads the constants of the build as Lean loaded them, the attributes RG1011 reads, the claimed modules, which modules Lean read as `module` files, and the profile. RG1002 to RG1005 follow what each constant mentions as Lean's kernel checks it, the relation the replay follows: its type, the value of a definition, theorem or opaque constant, the constructors and other types of an inductive type's block, a constructor's inductive type, the types of a recursor's block, and `Eq` for a quotient.

| Rule | What it refuses in a claimed module |
| --- | --- |
| RG1001 | An `axiom` declaration, even one nothing uses. |
| RG1002 | A constant that depends on `sorryAx`, directly or through an import. |
| RG1003 | A constant that depends on an axiom other than Lean's three, which RG1002 and RG1004 do not name. |
| RG1004 | A constant that depends on an axiom that `native_decide`, `decide +native` or `bv_decide` adds. |
| RG1005 | A constant that depends on an axiom the profile does not admit. |
| RG1006 | A constant that is `unsafe`, `partial` or named as a recursion helper without an exempted form (a `partial` recursion helper `b._unsafe_rec` beside its safe definition `b`, or the unsafe half `T.ctorIdx._impl` of a verified compiler-generated `ctorIdx` pair), a constant whose value directly mentions `Lean.Loop.mk` or `repeatM` (`while` and `repeat`), or a definition or opaque constant whose value directly mentions `Lean.Order.fix` (`partial_fixpoint`). |
| RG1011 | A constant with unexempted `@[implemented_by]` (other than the verified safe half `T.ctorIdx` of a compiler-generated `ctorIdx` pair) or `@[extern]`, a definition with an initialization function via `@[init]` or `@[builtin_init]`, or an exported (`global` or `scoped`) `@[csimp]` entry registered in a claimed module whose theorem is not declared in any claimed module. |
| RG1012 | A definition or opaque constant whose value mentions a panic form (`panicCore`, `panic`, `panicWithPos`, `panicWithPosWithDecl`, or a non-theorem constant whose name's last string component contains `!`, such as `set!`, `get!`, `head!`, `panic!`, `unreachable!`, `assert!`). |
| RG1013 | A claimed module whose file is not a Lean 4 `module` file. |
| RG2001 | Nothing: it is the `incomplete` verdict, for a build Regula cannot load, an input without the closed form, arguments other than one profile, a missing claimed module index for `@[csimp]` or replacement attributes, a claimed constant that Lean's import replaced and that is no theorem within the profile or has a recursion helper's name or forbidden replacement attributes, or a replay of the claim's cone that Lean's kernel does not accept. |

Write a loop with a known measure as well-founded recursion (`termination_by`) or as `for` over a finite collection, never `while`, `repeat`, `partial`, or `partial_fixpoint` in a claimed module, and never use `!`-panicking operations in claimed definitions (use total bounds-checked operations such as `ByteArray.set` or `?`-returning operations instead). A host effect in `IO` that runs until something outside the program happens takes an injected `(loop : Acorn.Host.Forever)` capability (`lean/Acorn/Host/Forever.lean`, 100% total in the claim) and iterates with `for _ in loop do`; the executable entry point in `Entry` supplies `Entry.Forever.unbounded` (`lean/Entry/Forever.lean`), whose `Entry.Forever.loopIO` uses `partial_fixpoint` outside the claim and is audited by `AcornTools.Native.IRCheck` and `AcornTools.Native.Routes` (`lean/AcornTools/Native/Routes/*.lean`) to emit IR and C self tail-jumps (`goto _start`). In Std's `Async` monad, which runs a continuation in a task, no such fixed point exists: the viewer's live-frame loop calls Std's own loop there, `EAsync.forIn`, which is trusted toolchain code. Turn an assumption into a hypothesis of the theorems that need it, never an `axiom`.

## Decision contracts

`Regula.Contract` and `Regula.Decision`, in Regula's library `RegulaContract`, give no verdict: no rule of Regula reads them. The sharded executing decision registries (`lean/Acorn/**/Decisions.lean`, sharing namespace `Acorn.Decisions`) state each decision function's contract as a `Regula.ExecutableContract` with a kind (`Regula.Decides`, `Regula.DecidesSoundly` or `Regula.DecidesCompletely`) and register the function with a declaration of type `Regula.RegisteredDecision`. The ownership audit requires a contract with a kind, in an executing decision registry (`Acorn.Decisions`) or a proof decision registry (`lean/AcornVerif/**/Decisions.lean` outside `AcornVerif.Intent`, sharing namespace `AcornVerif.Decisions`), for each registered function whose result is not `Decidable`, and counts only a contract about the whole function whose condition applies its kind to that function. Its subject is the function applied to nothing but the arguments its type takes implicitly, so a contract about one application such as `f x₀` does not count. Its condition is `K accepts spec`, which lacks the kind's last argument, so the contract applies it to the function, or `fun g => K accepts spec t`, where `t` contains `g`; any other form, such as `fun _ => Regula.Decides accepts spec id`, does not count.
