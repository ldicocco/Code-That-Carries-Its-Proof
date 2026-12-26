# One Theorem, Three Ways

> [!NOTE]
> **Sketch, 26 December 2026.** Part IV, the comparison made concrete. Builds on Chapters 1,
> 8, 11 and 15. Teaches: nothing new; it puts one theorem side by side in three systems.
> Volatility: medium. Checked against: Lean 4.34.1, AnTT at Rattle `3237c14`. The Lean and
> AnTT files exist and check (`code/lean/Book/Ch01/Split.lean`, `code/antt/src/Ch16.antt`);
> the Rattle crate waits for the compiler. Plan: Section 5, trial T7.

Comparisons of languages are easy to write and hard to trust, because the author chooses the
examples. This one has been in front of you since the first chapter. Split a bill of `total`
cents among `guests`, so that nothing is lost and no two shares differ by more than a cent.
We state it and prove it in Lean, in AnTT, and as the contract of a Rattle function that fills
a slice in place.

The three texts say the same. They differ in what they make easy and in what they ask you to
believe, and it is these differences that the chapter collects.

**In this chapter you will learn:**

- how one statement looks in three notations, and which parts are only notation
- where each proof spends its lines
- what the Rattle version proves that the other two do not mention
- what happens in each when the program is wrong
- how to choose, for a given purpose, between a proof about a model and a proof about code

## The statement

Plan:

- The three statements in one table, clause by clause: the length, the sum, the largest
  difference. `Fair` as a record in AnTT, a conjunction in Lean, three named `ensures` in
  Rattle.
- What the first two never say, since their numbers are unbounded and their lists immutable:
  no overflow, no index out of bounds, nothing else in memory changed, it ends.

## In Lean

Plan:

- The proof of Chapter 1 again, now read for its cost: `omega` for the numbers, a `calc` for
  the sum of a list made of two constant parts, a lemma for membership.

## In AnTT

Plan:

- `split_sum` by hand and by `grind`. The lemma `shares_of_split`, whose "or" is the truncated
  one of Chapter 3, and why the library's choice reaches into our proof.
- Definitions shut by default: three `unfolding` lines that Lean did not need, and one break
  that they prevent.

## In Rattle

Draft: The function has a loop, so the proof has an invariant, and the invariant is where the
two worlds meet. On one side it speaks of a slice in memory that is half written. On the
other it speaks of a list, the one from the AnTT file, taken up to an index. Nothing else in
the proof mentions memory. The compiler has proved that part, on the strength of the borrow
that the function was given.

Plan:

- `fn split_into(total: u32, shares: &mut [u32])`, contract, invariant, measure, and the
  goals that the default tactic leaves.
- The theorem of `Ch16.antt` used as a lemma of the crate: the mathematics is proved once.

## When the program is wrong

Plan:

- `naive` in all three. AnTT's message is captured: refused with total 1 and guests 2. Lean's
  `omega` prints its own counterexample. Rattle's goal, with the source position.
- `last_pays`: loses nothing, is not fair, and fails in another clause.

## The bill for the bill

Plan:

- One table with date and machine: lines of statement, lines of proof, checking time, trusted
  parts. No totals and no winner.
- When a proof about a model is enough: an algorithm, a protocol, a design under discussion.
  When it is not: where the bug would be in the code.

## Examples

| File | Harness mode | State |
|---|---|---|
| `code/lean/Book/Ch01/Split.lean` | lean | checks |
| `code/antt/src/Ch16.antt` | antt | checks |
| `code/antt/messages/src/ch16_naive.antt`, `ch16_three_ways.antt` | antt-message | captured |
| `code/rattle/ch16_split_into` | rattle, run | to write |

> [!IMPORTANT]
> **Open questions.**
>
> - How to import `Ch16.antt` into a crate: as `lemmas/`, or as a library through
>   `rattle_logic`.
> - Clauses use `Prim.Native.Nat` and `native.List`; `Ch16.antt` was written with the same
>   native numbers, but its lists have to be checked against `native.List`.
> - Whether the comparison is fair to Lean: a version with `grind` may be shorter than ours.
