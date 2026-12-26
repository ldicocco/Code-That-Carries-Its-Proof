# Verifying Rust in Place

> [!NOTE]
> **Sketch, 26 December 2026.** Part IV. Builds on Chapters 8, 11, 15 and 16. Teaches: four
> tools for ordinary Rust (Kani, Verus, Creusot, Aeneas) and where Rattle stands among them.
> Volatility: very high; every tool is pinned on its own. Release pages seen on 26 December
> 2026: Verus `0.2026.12.20`, Kani 0.69.0, Creusot 0.16.0, Aeneas and Charon nightly builds of
> the same day. All but Creusot publish binaries for arm64 Linux. Plan: Section 5, trial T8.

Rattle asks you to leave Rust. For most readers this ends the discussion, and it need not.
Several tools take Rust as it is, or nearly as it is, and prove things about it today. If one
idea from this book reaches your work next month, it will probably come through one of them.

They have been built on different answers to three questions. Where does the statement live:
in the source, in a macro, in another file? Who does the proving: a solver, a model checker,
a person with a proof assistant? And what do you trust when it says yes? Rattle has answers
to the same questions, and seeing all of them on one function is the quickest way to
understand any of them.

**In this chapter you will learn:**

- how bounded model checking, SMT-based verification and translation to a prover differ
- what the splitter looks like in Kani, Verus, Creusot and Aeneas
- what each tool proves of it, how long that takes and what it leaves out
- who is trusted in each case, from the compiler to the solver
- how to choose one for a crate that you already have

## Three questions

Plan:

- The table that the chapter fills in: statement, prover, trusted parts, unsafe code, loops,
  what a failure looks like, license.
- Common to all: they read a form of the program that rustc has produced or checked (MIR, or
  LLBC from it), and they rely on the borrow checker for the memory part.

## Kani: every input, up to a bound

Plan:

- A `#[kani::proof]` harness, `kani::any()`, `kani::assume`. It looks like a property test and
  is not one: every value is covered, up to an unwinding bound.
- Chapter 1's `naive` gives a counterexample with concrete bytes. The bound is the catch, and
  loop contracts are the way out of it.
- The lowest cost of entry of the four. Start here.

## Verus: the statement beside the code

Plan:

- `requires`, `ensures`, `invariant`, `decreases` in a macro; `spec`, `proof` and `exec`
  code. Mathematical `int` in specifications.
- The splitter with its loop, and the solver's message for a missing invariant.
- Trusted: the encoding, Z3, rustc.

## Creusot: prophecy in the open

Plan:

- `#[requires]`, `#[ensures]`, the final value `^x` of a mutable borrow (Chapter 7), models
  with `@`. Proof by Why3 and several solvers.

## Aeneas: Rust read as a pure function

Draft: Aeneas takes another road. It uses what the borrow checker knows to translate a Rust
function into a pure function in Lean, with no memory in it. A function that takes a `&mut`
becomes a function that returns the new value. After that you are in Lean, with all that you
know from TPO, and the program is an ordinary term. Microsoft's SymCrypt library is being
verified in this way. The same translation carries the proof about one of AnTT's own kernels,
so that Rattle's trust, in one of its corners, rests on Aeneas and on Lean.

Plan:

- Charon, LLBC, the generated Lean file for `split_into`, and the theorem of Chapter 16 stated
  about it. This is the gap from the opening of Chapter 2, closed by translation.
- What is trusted: the translation. What is not covered: unsafe code, most concurrency.

## Side by side

Plan:

- The table, filled in from runs, with the date and the machine. Then Rattle's row: proofs
  checked by a kernel and a verified back end on one side; a language of its own, a trusted
  front end and one platform on the other.
- Advice by situation: a parser of untrusted input, an algorithm with a tricky loop, unsafe
  code, a protocol.

## Examples

| Folder | Harness mode | Runs in |
|---|---|---|
| `code/verifiers/kani`, `verus`, `creusot`, `aeneas` | one kind for each tool | the `verifiers` image |
| one refused variant for each | message | the same |

> [!IMPORTANT]
> **Open questions.**
>
> - The author decides whether the third image is worth its size (see the plan, Section 8).
>   Binaries exist for arm64 Linux, except for Creusot, which has to be built with opam and
>   cargo.
> - Each tool pins its own Rust toolchain; expect several gigabytes.
> - Prusti, Flux, hax and Gillian-Rust: a paragraph with links, or nothing?
> - Licenses: Verus MIT, Aeneas, Charon and Kani Apache-2.0, Creusot LGPL-2.1, as GitHub
>   reports them (check Kani's dual license).
