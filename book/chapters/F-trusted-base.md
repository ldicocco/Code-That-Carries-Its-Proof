<!-- verified: rattle 3237c14 -->
# Appendix F · What Each Toolchain Trusts

A proof replaces trust in a program by trust in what checked it. This appendix lists what
that is for each toolchain in the book, and how to reduce it. Chapters 14, 18 and 19 give
the reasons.

Where the book's own verdicts are concerned, one more thing is on the list. They were made with the steps of
Rattle's compiler, run one by one by a script. Rattle's own build has confirmed those of Chapter 2, and only
those.

## AnTT

| For the claim | You trust |
|---|---|
| "this term has this type" | the main kernel (17,238 lines, with 8,233 more that hand terms to it), rustc and the allocator |
| the same, with native numbers | also the big-number library and the kernel's code for it |
| the same, with the cache | also the cache's folder and the rules for skipping (another 24,000 lines) |
| "this text means this statement" | the elaborator (410,123 lines) |
| "none of these terms proves falsity" (`antt-core`) | the statement of a theorem in Lean about a second kernel, and the tools that connect the two; the proof is unpublished |

The line counts are those of AnTT's overview. We counted again at the book's pin, with the program that its
authors use for this, and got the same numbers.

Things to know before you rely on a verdict, all from AnTT's own documentation:

- Both kernels are days old. "The main kernel has days of attack behind it, not months, and
  may have holes."
- Of 591 cases since the end of August in which something was accepted that should not have
  been, 31 led to a false statement being checked. Most of those went through the cache.
- Verdicts are vouched for on x86-64 Linux builds only.
- For "a verdict of record", use `--no-cache` or an empty cache folder of its own.
- `antt report` lists what a run took on trust.

## Lean 4

| For the claim | You trust |
|---|---|
| "this term has this type" | the kernel (5,850 lines, or 20,000 with its runtime, in AnTT's count) |
| "this text means this statement" | the elaborator, and any notation and macros in between |
| a theorem | the axioms that `#print axioms` lists; usually among `propext`, `Quot.sound` and `Classical.choice` |
| a proof by `native_decide` | also the compiler; `#print axioms` shows it |

Lean's advantage is its surroundings. Its proofs can be exported and checked again by
independent programs. AnTT's overview counts 25 of them and calls that "the strongest here". On
26 December 2026 the *Lean Kernel Arena* listed 34 besides the official one. Of these 29 checked
all of Mathlib, and nine came with a proof of consistency, according to their authors. Lean has had soundness bugs too, and the same page
counts eight fixes in two releases of 2026.

## Rattle

A verdict on a program without foreign code rests on AnTT and on:

| What | Why it cannot be proved away | How it is checked instead |
|---|---|---|
| the front end | Rattle's source language has no formal semantics; proofs are about MIR | tests against an independent compiler |
| the semantics of MIR and the program logic's definitions | they say what a program *means* | reading, tests |
| the standard library's contracts | callers rely on them | reading; the library's code is proved against them |
| the model of x86-64 and Linux | the real ones are not mathematics | tests, mostly on emulated processors |
| the driver and the `rattle` executable | the executable links AnTT and is built without proofs | the bootstrap's comparison; a recheck with AnTT alone |
| Bazel, the rules, the caches | they decide what is checked | |

The borrow checker and the generator of proofs are *not* on the list. If they are wrong, a
proof fails. A verdict also needs the theorem of every crate below the program. We left one out to
see, and the compiler refused.

Four things add to the list:

- **Foreign code.** Each foreign function's contract becomes an axiom. "One false axiom voids
  every guarantee", and the guarantee ends at MIR instead of the executable.
- **Axioms** such as excluded middle, which a crate must ask for, and every crate above it too.
- **Unproved modules**, which `BUILD.bazel` lists. Rattle's library has some, and a program that reaches
  one gets no verdict.
- **Steps run by hand**, as the book's `check.sh` does. Rattle's threat model lists stale files as a
  known hole and tells how its authors once got a false contract accepted that way. The script deletes
  what an earlier run has left before it repeats a step. For a verdict of record use Rattle's own build.

Below the executable there may be more. On a Mac with Apple silicon Rosetta translates every
instruction once more, and no proof covers that. Chapter 18 follows the chain from the text to the
processor, and says of each step whether it is proved or tested.

And some things are never claimed: how long a program takes, how much memory it uses, what
an observer can learn from its timing, and that it does not run out of stack.

## Tools for existing Rust

| Tool | What decides | You trust | What is known about that |
|---|---|---|---|
| Aeneas | Lean's kernel | Charon and Aeneas, which translate Rust to Lean; their models of the standard library | its way of stepping through a program is a correct borrow checker, proved by its authors |
| Verus | Z3 | the translation into formulas, the contracts given to the standard library, Z3 | *VerusBelt* proves its proof-oriented types sound, and names the translation as "entirely trusted code" |
| Creusot | any one of several solvers | the translation, Why3, each solver | *RustHornBelt* proves the idea of prophecies sound |
| Kani | CBMC with a SAT solver | the translation, CBMC, the solver, and that your bounds are large enough | a loop that needs more rounds than the bound is reported |
| rustc | types and borrows | itself; every `unsafe` block | *RustBelt*, for a model of the language |

For all four, rustc comes twice. Its front end supplies the program that is verified, and its back
end compiles the program afterward. Neither is proved. A mistake in the second is what Rattle's theorem
about its compiler excludes, and these tools cannot. Chapter 17 compares them on one function.

## Second opinions

| | Command | What it finds |
|---|---|---|
| Lean | `lake env leanchecker MODULE` | what got past the kernel by a trick; it is the same kernel |
| Lean | an external checker, such as `nanoda`, in a current version | also faults of the kernel |
| AnTT | `antt check --no-cache .` | what an old or a foreign cache claimed |
| AnTT | `antt-core CACHE_FOLDER`, after a check into an empty cache | also faults of the main kernel, as far as the second does not share them |

`tools/run_examples.py` runs `leanchecker` and `antt-core` on all the proofs of this book.

## Ways around a proof

Each of these tools has ways to skip a proof, for good reasons. If somebody else has written the proof, you
want to know them (Chapter 20).

| Tool | What skips a proof | How to see it |
|---|---|---|
| Rattle | `proved = False`, `unproved`, `axioms` in `BUILD.bazel` | read the build file; the verdict prints the axioms |
| AnTT | `axiom` | refused, unless the project lists it |
| Lean 4 | `sorry`, `axiom`, `native_decide` | `#print axioms`; from Lean 4.35 on also `lake check` and `lake comparator` |
| Kani | `kani::assume`, a bound without its assertion | read the harness |
| Verus | `assume`, `admit`, `external_body`, `assume_specification` | the option `--no-cheating` refuses them |
| Creusot | `#[trusted]` | search for it |

None of these checks helps against a statement that says too little.

## A checklist for a verdict

1. Which axioms does it print? Do you know each of them?
2. Did it run without a cache, or with one that only you can write to?
3. On which platform?
4. Are there modules that are listed as unproved?
5. Is there foreign code?
6. Who wrote the statement, and who has read it? Chapter 19 has a second list for that.
7. Which types and models does the statement mention? What do they derive, and who may change them? They are
   part of it (Chapter 21).
8. Does the build fail if you give it a false theorem? Keep one in it.
9. Which mistakes in the program does the statement let pass? Put some in and see (Chapter 21).
