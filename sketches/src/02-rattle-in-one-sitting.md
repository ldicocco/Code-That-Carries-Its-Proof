# Rattle in One Sitting

> [!NOTE]
> **Sketch, 26 December 2026.** Part I, the first chapter that builds a Rattle crate.
> Builds on Chapter 1. Teaches: the folders of a crate, the Rust dialect, `requires`,
> `ensures`, `#[total]`, the default tactic, a goal, a verdict. Volatility: high (Rattle's
> documentation says that the syntax of contracts is still changing). Checked against:
> Rattle `3237c14`, its guide, reference and threat model. Plan: Sections 5 and 6, trials
> T3 to T6. Waits for the compiler's bootstrap; every listing will come from
> `code/rattle/`.

Chapter 1 ended with a theorem about a function, written beside the function in another
language. That arrangement has a gap in the middle. The Lean function and the Rust function
look alike, and nothing but our eyes says that they are the same. Close the gap, and the
proof is about the program that runs.

There are two ways to close it. You can translate the Rust program into the prover's
language by a tool that you trust, which is what Chapter 17 looks at. Or you can build a
compiler that reads the program and the statement together, and that gives you no
executable until the proof checks. Rattle is an experiment in the second way. This chapter
builds one crate from an empty folder to an executable, breaks it on purpose, and reads what
the compiler says in each case.

You do not need to know Rattle, and you need not plan to use it. It was published as a
research project, its authors do not present it as a language to adopt, and it may never
become one. It is the clearest place today to see all the parts at once.

**In this chapter you will learn:**

- where a crate keeps its code, its specification and its proofs, and which of them a reader
  must read
- how a contract is attached to a function, and what the text inside its braces is
- what the compiler proves by itself and what it leaves to you as a goal
- how a wrong program and a weak invariant are refused, and how the two messages differ
- how ordinary Rust gets in without any contract, and what is then guaranteed
- what a verdict says, and three things that it does not say

## A crate with nothing in it

Plan:

- The folder: `BUILD.bazel`, `src/main.rt`, `specs/Lib.antt`, `proofs/Lib.antt`. A table
  with the reader of each: a person reads `src/` signatures and `specs/`; a machine reads
  `proofs/`.
- `main` returns its exit status as a `u8`, so the first program needs no IO and may be
  `#[total]`: `ensures { result ≡ 7 }`, run it, `echo $?`.
- Bazel in one paragraph and no more; Appendix A has the commands and the image.

## A function and its contract

Draft: A contract is written between the signature and the body, in clauses.

```rattle,ignore
#[total]
pub fn max(x: u8, y: u8) -> u8
    ensures { result ≡ specs.larger x y }
{
    if x < y { y } else { x }
}
```

What stands inside the braces is not Rattle. It is AnTT, the proof language that Chapter 4
introduces, and it never runs. In it `x` is not a byte but the natural number that the byte
stands for, `result` is the value that the function returns, and `≡` says that two things
are equal, as a proposition. `specs.larger` is a definition from the crate's own `specs/`
folder. A clause cannot call a Rattle function, so the vocabulary of a contract always lives
apart from the code that has to meet it.

Plan:

- Why `larger` is not the same as `max` although the two look alike: one is a definition on
  ℕ that we read, the other is code that we need not.
- `#[total]`: no panic, and it ends. The four marks in a small table.

## The goal that is left

Plan:

- Build without a proof and show the captured message: one goal, `returns`, with what is
  known (`if-x-y.branch`).
- The answer as a record with one field per goal; then the default tactic in one line, and
  the same crate with no handwritten proof at all.
- The distinction that carries the rest of the book: the compiler did the part about
  memory, a tactic did the arithmetic, the kernel checked both.

## The bill again

Plan:

- Chapter 1's splitter as a contract. `split_first(total, guests)` returns the share of the
  first guests and how many of them pay a cent more, so that no loop is needed yet (loops
  are Chapter 11).
- Three refusals, each a crate under `code/rattle/refused/`: division with no
  `requires { 0 < guests }`; an addition that can overflow; the formula that loses cents.
- What the messages share: a name, a place in the source, the facts, the goal.

## Ordinary Rust, let in

Plan:

- The Rust dialect: `#![dialect(Rust)]` or a `.rs` file. Overflow and bad indices panic, and
  no contract is needed. What is proved is safety alone: it may still panic, run forever or
  print anything.
- The example: Chapter 1's harness-free `spread`, unchanged, as a `.rs` file.
- The migration path that this suggests, one function at a time.

## What the verdict says

Plan:

- A passing build prints nothing about its proofs, except axioms. What stands behind the
  silence: no undefined behavior for any input and any schedule, and `main`'s contract.
- What it does not say: that the statement is the right one; that the program does not run
  out of stack; anything about time.
- `rattle build --unproved`, and why it guarantees nothing, not even memory safety in safe
  code: the checks that Rust would make at run time are not there, since a proof was to
  replace them.

## Examples

| Crate | Harness mode | Shows |
|---|---|---|
| `code/rattle/ch02_seven` | rattle, run | the smallest total program |
| `code/rattle/ch02_max` | rattle, run | a contract, a goal, a proof |
| `code/rattle/ch02_split` | rattle, run | the splitter's arithmetic |
| `code/rattle/refused/ch02_*` | rattle-fail, message | the three refusals |
| `code/rattle/ch02_rust` | rattle, run | the Rust dialect |

> [!IMPORTANT]
> **Open questions.**
>
> - The bootstrap has to finish first (trial T4); if it cannot on this machine, the author
>   decides between more memory for Docker and a prebuilt compiler from one of the forks
>   (Appendix I).
> - Are the messages stable enough to snapshot (T6)? They contain long lines, so the
>   harness may have to keep only the goal.
> - How long does one verified build take under Rosetta? The chapter must say so honestly,
>   with the machine.
> - Whether `split_first` leaves any goal that the default tactic does not close.
