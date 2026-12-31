# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## What this is

A translator, written in Lean 4, from **core-LLZK** programs (a small intermediate language designed
to model LLZK/circom-style zero-knowledge circuits) to constraint systems over finite fields and
booleans, printed as SMT-LIB2 or JSON.

There are two implementations, which are separate Lean packages, each with its own `lakefile.toml`
and `lean-toolchain`:

| | with-proofs | no-proof |
|---|---|---|
| Package | `corellzk2smt/` | `llzk/` |
| Correctness proof | yes | no |
| Executable | `corellzk2smt_cli` | `llzk_cli` |

- Both are developed in the branch `main`. The branch `corellzk2smt`, where with-proofs was developed
  before, is not used anymore, and its copy of `llzk/` is outdated.
- **No-proof is the reference for the functionality.** Features and encodings are ported from it to
  with-proofs, together with their proof. Files, functions and comments should stay similar in both,
  so that a change in one is easy to port to the other.
- A bug found in one version is often in the other one as well: check both.

The rest of this file is about with-proofs.

## Commands

Run from inside `corellzk2smt/`:

```sh
lake build                      # ONLY the command line tool: it does not check the proofs
lake build Corellzk2smt         # the library with all the correctness proofs (some minutes)
lake build Corellzk2smt.SymExec.ArrayCmds         # a single file (fast iteration)
lake build Corellzk2smt.FFConstraints.Tests Corellzk2smt.Language.Core.Analysis.Tests   # the tests
```

After changing anything run the first two, and the tests. The first build gets mathlib, which is
slow. The tests are not part of the library, so they have to be built explicitly. They are `example`s
and `#eval`s; an `#eval` prints `OK` or `FAIL: ...` and does not stop the build, so look for `FAIL`
in the output.

```sh
.lake/build/bin/corellzk2smt_cli --help
.lake/build/bin/corellzk2smt_cli -zk g64 -se -o output.smt2 input.core              # to SMT-LIB2
.lake/build/bin/corellzk2smt_cli -zk g64 -se -smt2 json -o output.json input.core   # to JSON
.lake/build/bin/corellzk2smt_cli -zk f11 -pp input.core                # parse and pretty print
```

`-zk` is the field: `f5`, `f7` and `f11` are tiny fields for debugging, `g64` is Goldilocks, and see
`--help` for the others. `-indent` makes the SMT-LIB2 output readable, and `--stats` prints the size
of the formula. There are example programs in `test_progs/`.

## Architecture

Under `corellzk2smt/Corellzk2smt/`:

1. **`Basic.lean`, `Primes.lean`, `Config.lean`**: `ZKConfig` has the prime `p` and its number of bits
   `k`, and everything is parametrized by it (`FF c := ZMod c.p`). `GlobalConfig` has the options of
   the printer and of the symbolic execution.
2. **`Language/Core/Syntax/`**: the grammar (`AST.lean`), lexer, parser and printer. Functions are not
   recursive: they can only call functions that appear earlier in the program. Functions declared with
   `def` are translated to macros. Those declared with `func` are evaluated during symbolic execution
   when they are called, so their arguments must be constants.
3. **`Language/Core/Semantics/`**: the semantics, as an interpreter. `Basic.lean` has the operations
   (`eval*`) and `BigStep.lean` the commands and functions.
4. **`Language/Core/Analysis/`**: liveness, defined and used variables, and removal of useless
   commands (`-ru`).
5. **`SymExec/`**: symbolic execution, with the same structure as the semantics (`seCmd`, `seCmds`,
   ... instead of `evalCmd`, `evalCmds`, ...). It generates a symbolic environment and a formula.
   Arithmetic, boolean and bitwise expressions and arrays have a file each. A symbolic variable can
   store its bits (`BinaryExpansion.lean`), so that they are not computed twice.
6. **`SymExec/Correctness/`**: the proofs, with one file for each of the above, and the main theorem
   `seExecProg_call_correct` in `Main.lean`.
7. **`FFConstraints/`**: the terms, formulas and macros that symbolic execution generates
   (`Basic.lean`), their semantics (`Satisfiability.lean`), lemmas about it (`Lemmas.lean`), the
   printers to SMT-LIB2 and JSON (`SMT.lean`), and the statistics (`Stats.lean`).
   `FunctionalFormula.lean` and `notes.md` are a theory of functional formulas, that the correctness
   proof does not import.

`Main.lean`, next to `Corellzk2smt/`, is the command line interface.

## What is proved

For every program that is translated successfully, and for any prime, an assignment that satisfies
the generated formula corresponds to an execution of the program, and vice versa. It says nothing
about programs for which the translation gives an error. The lexer, the parser and the printers are
not verified. Neither is the removal of useless commands (`-ru`): with this option, what is proved is
about the program after the removal.

There must be no `sorry` in the library, and the main theorem must depend only on `propext`,
`Classical.choice` and `Quot.sound`. To check it, run `lake env lean` on a file with:

```lean
import Corellzk2smt
#print axioms Corellzk2smt.SymExec.Correctness.Main.seExecProg_call_correct
```

`Primes.lean` states as axioms that the big primes are primes, except for Goldilocks, which is proved.
They are used only to define the fields, so they do not appear in the main theorem.

## Conventions

- **Evaluate whatever can be evaluated** during symbolic execution. The size and shape of the formula
  matter to the tools that read it, so do not create variables or constraints that can be avoided
  (e.g., for bits that are known).
- **When something cannot be translated, give an error**, never a formula that could be wrong.
- **Do not use monads in the semantics and in the symbolic execution**: use `match` on `Except`, it
  makes the proofs simpler.
- **Lemmas go to `SymExec/Correctness/`**, not to the files that the command line tool imports.
- **Symbolic execution does not use liveness information**, unlike no-proof. This is on purpose.
- In the proofs, avoid `grind` and unrestricted `simp` when the context is large: they are very slow.

### Adding an operator

A new operator needs a case in `AST.lean`, the lexer, parser and printer, an `eval*` function in
`Semantics/Basic.lean`, its symbolic execution in `SymExec/`, and its proof in `SymExec/Correctness/`.
Check its meaning in the documentation of the LLZK dialects
(https://project-llzk.github.io/llzk-lib/main/dialects.html).

Things that are easy to get wrong:
- Comparisons are signed: values from `midpoint = p/2 + 1` on are negative (`toSigned`). The bounds of
  the `range` formula are signed as well.
- Bitwise operations convert to `BitVec c.k` and back. `2^k` is bigger than `p`, so the result of
  `not`, `or`, `xor` or `shl` can be `p` or more, and then it is reduced modulo `p`.
- The bits stored with a variable must be those of its value. After an `if`, the bits computed in only
  one of the branches cannot be used.

A cheap way to find mistakes before starting a proof is to translate small programs in `f5` or `f11`,
and to check with a solver, for all inputs, that the formula has exactly the expected result.

### Termination proofs

`evalCmd`/`evalCmds`/`evalIfStmt` and `seCmd`/`seCmds`/`seIfStmt` are mutually recursive, and need
explicit `termination_by`/`decreasing_by` proofs, because unrolling `loop_exp` to `loop` is not
structurally decreasing. The measure is lexicographic: `(numOfLoopExpCom(s), sizeOfCom(s))`, defined in
`AST.lean`, and in the semantics also the number of functions of the program before them. For a new
case, follow the existing `decreasing_by` proofs instead of using a new measure.
