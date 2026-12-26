# What Should Survive

> [!NOTE]
> **Sketch, 26 December 2026.** The last chapter. Builds on all of them. Teaches: which ideas
> are independent of Rattle, and how to use them now. Volatility: high for the tools, low for
> the ideas. Plan: Sections 1 and 5.

Rattle may be forgotten in two years. It was published as an experiment, it runs on one
platform, and its own documentation lists what is missing with more patience than most
products show for their features. Nobody has to learn it for its own sake, and this book has
said so from its first page.

The question with which it began will not be forgotten, since it gets more pressing every
month. Who reads all this code? This chapter separates the answer from the experiment. Some
parts of Rattle are details. Some are bets that may be lost. And some are ideas that were
right before Rattle existed and will be right after it, and you can use most of those on
Monday, in the language that you already work in.

**In this chapter you will learn:**

- seven ideas from this book that do not need Rattle
- how to use each of them in Rust, today, and at what cost
- which of Rattle's bets are open, and what would settle them
- what may reach mainstream languages first
- where to go on reading

## Seven ideas

Plan, each with "the idea", "in Rattle", "on Monday":

1. **Statement and proof live apart.** Reviewers read one of them. Monday: contracts in
   documentation comments, property tests that quote them, and a rule for who may edit both.
2. **A checker should be simple and its input clever.** Certificates. Monday: return the
   witness along with the answer, and check it, as Chapter 1 did with the split.
3. **Types that mention values.** Monday: newtypes with one constructor, const generics,
   typestate.
4. **An operator is a claim.** Monday: `checked_`, `clippy::arithmetic_side_effects`, Kani on the
   small functions that count money.
5. **Not forgotten silently.** Monday: `#[must_use]`, a consuming `finish(self)`.
6. **Effects in the signature.** Monday: capabilities as arguments.
7. **Say what is not covered.** Monday: the page from Chapter 21, for a service with no
   proofs at all.

## Bets that are still open

Plan:

- A language of its own, against annotations on Rust (Chapter 17).
- Proof terms and a small kernel, against solvers (Chapter 15).
- Dependent type theory for people, or as an assembly language for machines that no one reads.
- Verified down to the bytes: who needs it, who pays.
- What evidence would decide each. No predictions without a condition.

## What may come to Rust

Plan:

- Contracts in the language, the effort to verify the standard library, pattern types, types
  that must be used. State of each with a date and a link.

## A practice for next month

Draft: Choose the function in your code base that would cost the most if it were wrong and
that is shorter than a page. Write down what it promises, in a sentence and then as a
property. Give the property to a tool that searches, Kani or a property tester, and see what
it finds. If it finds nothing, state the same in Lean about a model of the function, and let
an agent try to prove it. You will know more about that function afterward than about any
other in the code base, and it will have taken an afternoon.

## Where to go on

Plan: by interest: more type theory (TPO, then the texts of Appendix I), more Lean, more
program logic, Rattle's own documentation in the order in which it can be read.

## Examples

| File | Harness mode | Shows |
|---|---|---|
| `code/rust/examples/ch22_monday.rs` | rust | the seven ideas in plain Rust |
| `code/verifiers/kani/ch22_money` | kani | a money function with a harness |

> [!IMPORTANT]
> **Open questions.**
>
> - The list of seven is a first cut; revise it when the chapters exist.
> - Check the state of Rust's contracts (`core::contracts`) and pattern types on the day of
>   writing.
> - The author's own view belongs here. Leave room for it.
