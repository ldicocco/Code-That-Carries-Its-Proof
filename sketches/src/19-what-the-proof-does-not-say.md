# What the Proof Does Not Say

> [!NOTE]
> **Sketch, 26 December 2026.** Opens Part V, and is the chapter for reviewers. Builds on
> Chapters 1, 7, 8 and 18. Teaches: how true theorems mislead, how to read and test a
> contract. Volatility: low for the kinds of mistakes, high for the list of Rattle's traps.
> Checked against: Rattle `3237c14` (`THREAT_MODEL_DETAILS.md`, "Contracts that mislead").
> Plan: Section 5. Feeds Appendices E and F.

Two days after Rattle was published, a reader looked at one of its showpieces, a parser with
a machine-checked proof, and found three bugs in it. The proof was correct. The checker was
not fooled. The three bugs were in the specification: it said something slightly different
from what its authors wanted, and the parser met it exactly.

This is the normal case. When a verified program is wrong, the first place to look is the
statement, then the edges where the proof ends, and only then the prover. Chapter 1 promised
that a proof reduces what you must read. This chapter is about reading the rest well, because
now everything hangs on it.

**In this chapter you will learn:**

- the common ways in which a statement says less than it seems to
- six mistakes that a checker accepts in silence, in Lean and in Rattle
- how to test a specification before anybody proves it
- why a wrong program is the best test of a contract
- how to review a contract, with a checklist
- which kinds of requirements do not belong in a contract at all

## A true theorem about the wrong thing

Plan:

- The parser: what the three findings were, from the post, in terms of what the statement left
  out. Without schadenfreude: the authors published everything that was needed to find them.
- Cedar's numbers as a second witness: four bugs found by proving, twenty-one by differential
  and property testing. Proofs and tests find different things.

## Six ways to say too little

Plan, one small checked example for each, in the system where it bites most:

- **Vacuous.** A `requires` that nobody can meet. Everything follows, and only a caller will
  notice.
- **Half of it.** "The output is sorted", and the empty list is sorted. Chapter 1's suite again.
- **Captured.** In Rattle, `Some LIMIT` in a pattern binds a new name and matches any `Some`.
  The same trap that Rust warns about, here without a warning.
- **Arithmetic of another kind.** `-` stops at zero and division by zero gives zero, in Lean
  and in AnTT. `a - b + b ≡ a` is false, `x / 0 ≡ 0` is true.
- **Blind.** Equality of models, where the model forgets (Chapter 7).
- **Not for ever.** `ensures` holds *if* it returns.

## Testing a statement

Draft: You can test a contract before there is a proof, and without a program. Ask three
questions of it. Is there an input that meets the precondition? Take the most ordinary one
that you can think of, and prove it. Is there an output that meets the postcondition for that
input? And, the question that finds most, is there an output that should be refused and is
not? The best source of such outputs is a wrong program. If the contract accepts a function
that returns the empty list, it is that contract which has the bug.

Plan:

- Mutants: take the correct program, break it in ten small ways, and see which ones still get
  a proof. Chapter 1's four versions were the first instance of this. Harness mode
  `rattle-fail` for each mutant.
- Executable specifications: run `specs/` on examples (`antt nf`, Lean's `#eval`), compare
  with an implementation that exists (differential testing).
- Two contracts by two authors, and a proof that they are equivalent; or the place where they
  are not.

## Reviewing a contract

Plan:

- A checklist of one page, meant to be copied: names, preconditions, every output mentioned,
  what stays the same, failure, termination, units, edge values, imports. For generated
  contracts, two more: what changed in the *statement* since the last review, and which
  axioms the verdict prints.
- Read the diff of `specs/` first. If it is empty, a change of the code needs little reading.

## Outside the statement

Plan:

- Time, memory, power, side channels; usability; what the customer meant. Stack overflow.
- The prover itself: soundness bugs do exist, in every system named here, and how much worry
  they deserve.

## Examples

| File | Harness mode | Shows |
|---|---|---|
| `code/lean/Book/Ch19/TooLittle.lean`, `code/antt/src/Ch19.antt` | lean, antt | six true and useless theorems |
| `code/rattle/ch19_capture` | rattle, run | the pattern that captures |
| `code/rattle/refused/ch19_mutants` | rattle-fail | mutants against a contract |

> [!IMPORTANT]
> **Open questions.**
>
> - Retell the three findings from the primary post, and check its statement that they were
>   fixed in a fork.
> - The list of misleading contracts in Rattle's documentation is long; choose two and link
>   the rest.
> - Does Rattle warn about any of the six by the time of writing?
