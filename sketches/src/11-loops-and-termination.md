# Loops, Measures and Termination

> [!NOTE]
> **Sketch, 26 December 2026.** Part III. Builds on Chapters 3 (induction) and 8. Teaches:
> loop invariants, measures, recursion that ends, `proofs/Invariants.antt`, the same loop in
> Lean. Volatility: high for Rattle's file format, low for the ideas. Checked against:
> Rattle `3237c14`, Lean 4.34.1. Plan: Section 5.

Read a loop that you did not write, and try to say what it does. You will probably run it in
your head for two or three turns and then guess the pattern. The guess is usually right. It
is also the moment at which most reviews go wrong, since the interesting turns are the first
one, the last one, and the one where two counters meet.

A proof has no access to "and so on". It cannot run the loop, because it does not know how
many turns there will be. All it can do is what induction does: say what is true before every
turn, show that one turn keeps it true, and see what it means when the loop stops. The
sentence that is true before every turn is the loop's invariant. Finding it is the creative
part of program proof, for people and for language models alike, and it is the point at which
a proof attempt usually fails.

**In this chapter you will learn:**

- what an invariant is, and why it is an induction hypothesis under another name
- a way to find one, starting from the postcondition
- the three obligations of a loop, and how to tell from a failed goal which one broke
- what a measure is and why it must be a natural number
- how recursive functions are treated, and how that differs from loops
- what the same loop looks like in Lean, as recursion and with `Std.Do`

## The sentence that stays true

Plan:

- `spread` with a loop: hand out `total % guests` cents, one per guest. Trace it for
  (100, 3), and write what is true at each line: "handed out + left = total".
- The picture: one box for the turn, the invariant on both sides.
- Induction and loops side by side: base case and entry, step and body, conclusion and exit.

## Finding it

Draft: Start from the end. After the loop you want `sum shares ≡ total`. During the loop this
is false, because some of the money has not been handed out. So write down what is true
instead, by giving the missing part a name: `sum shares + left ≡ total`. When `left` reaches
zero, the sentence becomes the one that you wanted. A great many invariants are found in this
way: take the postcondition, and replace a constant by a variable that arrives at it.

Plan:

- The three classic failures, each with the goal it leaves: too weak at the end, not kept by
  a turn, not true at the start. A crate for each, message captured.
- The bound that everybody forgets, `i ≤ length`, and why the checker asks for it.

## Writing it down for Rattle

Plan:

- `proofs/Invariants.antt`: one record per function, `loop-x = λ now. …` and
  `loop-x-measure = λ now. …`. The compiler generates the type of the record.
- Follow `count_above` from Rattle's reference in full: the invariant speaks about the part
  already seen, one lemma about `above` and `++`.
- Why it stands in `proofs/` and not in the source: readers of a contract do not need it. What
  Verus and Dafny do instead, and the argument for each.

## Something must run out

Plan:

- The measure: a number that gets smaller and cannot go below zero. Why ℕ, and what goes
  wrong with ℤ and with floats.
- Euclid's algorithm, whose measure is not the loop variable. Collatz, for which nobody has
  one: total is a claim about our knowledge too.
- `f-size` for recursion; Lean's `termination_by` and `decreasing_by`; AnTT's structural
  recursion and its refusal `NotStructural` from Chapter 3.

## The same loop in Lean

Plan:

- As a recursive function with a proof by induction. Then as an imperative `do` block with
  `mvcgen` from `Std.Do` and an invariant.
- A table: where the invariant is written, what is generated, what is left.

## Putting it together

Plan: binary search over price levels. Two bounds, a measure, a postcondition with two cases
(found, absent), and the famous overflow in `(lo + hi) / 2`, which here cannot be missed,
since it is a goal.

## Examples

| File | Harness mode | Shows |
|---|---|---|
| `code/rattle/ch11_spread`, `ch11_count`, `ch11_search` | rattle, run | invariants and measures |
| `code/rattle/refused/ch11_*` | rattle-fail, message | the three failures |
| `code/lean/Book/Ch11/Loops.lean` | lean | recursion, `mvcgen` |

> [!IMPORTANT]
> **Open questions.**
>
> - Is `Std.Do` in Lean core 4.34 stable enough to teach? Check its documentation for a
>   warning.
> - Which lemmas about lists does Rattle's library already have for `for x in slice`?
> - The claim that invariants are where models fail needs a source, or it has to be
>   softened.
