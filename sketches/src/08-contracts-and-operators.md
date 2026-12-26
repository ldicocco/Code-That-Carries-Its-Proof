# Contracts and Operators

> [!NOTE]
> **Sketch, 26 December 2026.** Part II, its center. Builds on Chapters 2, 5 and 7.
> Teaches: `requires`, `ensures`, total and partial correctness, operators as obligations,
> how goals arise, modular reasoning at a call. Volatility: high for clause names, low for
> the ideas. Checked against: Rattle `3237c14`, Lean 4.34.1 (`Std.Do`). Plan: Section 5.

In a debug build, Rust checks `a + b` for overflow and panics. In a release build it wraps.
Neither is what you meant, which was that this sum fits. Usually you know why it fits, and
the reason is somewhere in your head: the parts of a bill cannot exceed the bill, and the
bill was a `u32`. Rattle asks for that reason. Every `+` in the program is a small claim, and
until the claim is proved there is no executable.

That sounds unbearable, and for some programs it is. Two things make it bearable. Most of
these claims are linear arithmetic, which a tactic settles without being asked. And a claim
that it cannot settle is, surprisingly often, false.

**In this chapter you will learn:**

- what a contract promises to the caller and what it demands, and who proves which
- how a contract is a type, the one from Chapter 5, written beside the function
- why an operator is a function with a `requires`
- how a compiler turns a body and a contract into a list of goals
- why a caller sees the contract and never the body, and what that buys at scale
- the difference between "if it returns, then" and "it returns, and"

## A contract is a type

Plan:

- `(x : A) → P x → (y : B) × Q x y`: the precondition is an argument, the postcondition is the
  second half of the result. Then Rattle's clause syntax as another way to write this for a
  function that also touches memory.
- Hoare's triples in a paragraph, since the literature uses them. TPO, Chapter 31 proved
  programs in Lean; what is new is that the program is not written in the prover.

## The operator table

Plan:

- The obligations from the guide: `+ - *`, `/ %`, shifts, indexing, slicing, `as`, float
  arithmetic. Next to each: what Rust does in debug, in release, and what the reader's own
  code should have used.
- `wrapping_add` and `checked_add` still exist and say what they do. The operator means the
  mathematical operation, or nothing.
- Why the run-time check is *gone* from the executable, and what follows for unproved builds
  (Chapter 2).

## Where goals come from

Draft: Take three lines, `let half = a / 2; let rest = a - half; half + rest`, with the claim
that the result is `a`. Read them from the end. For the result to be `a` after the last
line, `half + rest` must be `a` and must fit a `u32` before it. For that to hold after the
second line, `half + (a - half)` must be `a` and `half` must not exceed `a`. For that to hold
after the first, the same must be true with `a / 2` in place of `half`. What remains at the
top speaks only of `a`, and it can be handed to a prover that has never heard of programs.

Plan:

- The name for this (weakest precondition), and that it is a function from programs and
  postconditions to propositions. Implement it in Lean for a toy language in about thirty
  lines, and prove it sound; this is the smallest honest model of what the compiler does.
- Rattle's own direction: it collects known facts forward, and prints them with each goal.
  The two views give the same goals.
- Branches double the facts, loops need help (Chapter 11).

## Who proves what at a call

Plan:

- The caller proves `requires` and receives `ensures`. The callee does the reverse. A figure
  with the two sides.
- Modularity: change a body and no caller is checked again. The price: a true fact that is
  not in the `ensures` does not exist for the caller. A crate where a proof fails for this
  reason alone, and the one-line cure.
- Contracts of closures: `F: Fn(u8)` brings its own `requires`.

## Total, partial, and the word "if"

Plan:

- The marks: nothing, `#[never_panics]`, `#[total]`, `#[partial]`, `#[unconfined]`. A function
  that never returns meets every `ensures`. A small wrong program that is accepted, because
  its author forgot `#[total]`.
- What total does not promise: stack, time.

## Putting it together

Plan: `split` with a slice for its output, from an empty contract to a full one. Six drafts of
the contract; for each, a wrong body that it lets through. The last lets none of ours through,
which is not the same as none (Chapter 19).

## Examples

| File | Harness mode | Shows |
|---|---|---|
| `code/lean/Book/Ch08/Wp.lean` | lean | a weakest precondition calculus with its soundness |
| `code/rattle/ch08_operators` | rattle, run | one function per row of the table |
| `code/rattle/refused/ch08_*` | rattle-fail, message | overflow, a missing `ensures` |
| `code/rattle/ch08_drafts` | rattle, run | wrong bodies that weak contracts accept |

> [!IMPORTANT]
> **Open questions.**
>
> - Read `compiler/proving/README.md` closely before describing how Rattle generates goals.
> - Whether Lean's `Std.Do` (`mvcgen`) should appear here or only in Chapter 11.
> - Is overflow the right first example for readers who mostly write web services? Indexing
>   may be closer to home.
