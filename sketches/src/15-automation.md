# Automation

> [!NOTE]
> **Sketch, 26 December 2026.** Part IV. Builds on Chapters 4 and 14, and on Appendix D,
> which is the reference to this chapter's story. Teaches: tactics as programs that write
> terms, decision procedures, congruence closure, SMT with and without certificates.
> Volatility: medium. Checked against: Lean 4.34.1, AnTT at Rattle `3237c14`. Plan: Section 5.

In Chapter 1 a single word, `omega`, closed a goal about division that would have taken a
page by hand. It is tempting to think of such a word as an oracle. It is nothing of the kind.
It is a program that searches for a proof and writes it down, and the kernel reads what it
wrote. If the search is wrong, the kernel refuses, and nothing is lost but time.

This single fact decides how much cleverness a prover can afford. Search may be heuristic,
it may be randomized, it may be a language model. The checker does not care where a term came
from. The fact also separates two families of tools. Lean and AnTT ask the search for a proof
term. Verus, Dafny and many others ask an SMT solver for an answer, and believe it.

**In this chapter you will learn:**

- what a tactic produces, and how to look at it
- which goals `omega`, `simp`, congruence closure and `grind` are made for, and which not
- why the same goal is one line in one system and five in the other
- the difference between a script and a term, and what it means for repair
- what a solver without a certificate adds to the trusted base
- how to read a failure: refuted, not found, or out of budget

## What a tactic leaves behind

Plan:

- Print the term behind `omega` for a tiny goal, in Lean and in AnTT. Its size against the
  size of the goal.
- "Search is hard, checking is easy" as the thread of the whole book: certificates again
  (Chapter 1).

## Four engines

Plan:

- **Rewriting.** `simp` with a set of rules, `rw` with one. Loops and normal forms.
- **Linear arithmetic.** `omega`: what counts as linear, `/` and `%` by a constant, and the
  splitter's `guests * (total / guests)`, which is not linear until a lemma names it.
- **Congruence closure.** Equalities as merged classes; draw one.
- **`grind`.** All of these on one board, with cases and instances of lemmas. Lean's and
  AnTT's share the name and the idea; Appendix D lists where they differ.

## Scripts and terms

Draft: A Lean proof is often a script: a list of commands, each of which changes a state that
you can see only by running it. AnTT has no scripts by design. A tactic there is an expression
that stands where a term is wanted, so a proof keeps the shape of the thing that it proves,
with small holes that a search has filled. Scripts are quicker to write by trial and error.
Terms are easier to read cold, and they fail in one place instead of three commands later.
Which is better for a language model is an open question with good arguments on both sides,
and Chapter 20 returns to it.

Plan: one lemma both ways, then a change in a definition, and the two repairs.

## The answer without a proof

Plan:

- SMT in two pages: what Z3 is asked and what `unsat` means. Triggers and instability: a proof
  that breaks when an unrelated line is added. Verus's own remedies.
- Certificates: `bv_decide` checks one from a SAT solver, inside Lean.
- What is lost and gained: speed and reach against a trusted base of a different size
  (Appendix F).

## Three kinds of no

Plan:

- `omega` says no and gives a counterexample: the goal is false or a fact is missing.
- `NoProofFound`: nothing is known. Out of steps: ask again, with less.
- The habit worth having: before proving, try to refute. Chapter 16's `naive` is refused with
  total 1 and guests 2.

## Examples

| File | Harness mode | Shows |
|---|---|---|
| `code/lean/Book/Ch15/Engines.lean`, `code/antt/src/Ch15.antt` | lean, antt | one goal per engine |
| `code/antt/messages/src/ch15_*.antt` | antt-message | the three kinds of no |
| `code/lean/Book/Ch15/Repair.lean` | lean | a script before and after a change |

> [!IMPORTANT]
> **Open questions.**
>
> - Is Verus in the third image (Chapter 17)? The section on instability needs one example
>   that really happens.
> - Measure proof terms with a stated method, or leave the numbers out.
> - Keep Appendix D as the list, and this chapter as the explanation; avoid repeating it.
