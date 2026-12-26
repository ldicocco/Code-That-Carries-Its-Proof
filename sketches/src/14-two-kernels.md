# Two Kernels, Two Theories

> [!NOTE]
> **Sketch, 26 December 2026.** Opens Part IV. Builds on Chapters 3, 4 and 6. Teaches: what
> a kernel is, `Prop` or none, proof irrelevance, quotients, univalence, axioms, universe
> levels, the size of what is trusted. Volatility: medium (both kernels change; the numbers
> carry dates). Checked against: Lean 4.34.1, AnTT at Rattle `3237c14` (its `overview.md` and
> kernel notes). Plan: Section 5. Feeds Appendix F.

A proof assistant is hundreds of thousands of lines of code, written by people, and it has
bugs like any other program of that size. The reason that you may believe its answers is an
old design, due to N. G. de Bruijn: whatever the large part does, its result is a term, and a
small part checks the term. If the small part is right, the large part may be as wrong as it
likes. The worst that it can do is fail.

That is the design. This chapter asks how well two systems live up to it, and on what theory
the small part stands in each. Lean and AnTT agree about nearly everything that this book has
used so far. Where they differ, the difference is instructive: it shows which of the rules
that you have come to take for granted were choices.

**In this chapter you will learn:**

- what a kernel checks, and what it takes on faith
- why Lean has a special sort for propositions and AnTT has none, and what each gains
- what it means that two proofs of the same thing are the same
- how each system builds quotients and function extensionality, by axiom or by construction
- how to ask a proof which axioms it rests on
- how large the trusted parts are, and why the count alone does not settle the matter

## The small part and the large part

Plan:

- Elaborator, term, kernel, for both. The figure from Chapter 3, extended with the cache and
  with native numbers.
- Independent checkers: Lean's many, `antt-core` for AnTT. What a second opinion is worth.

## A sort for propositions

Plan:

- Lean: `Prop` is impredicative, its proofs are equal by definition, and they are erased. The
  price: no choice of a program by looking at a proof, with exceptions (large elimination).
- AnTT: a proposition is a type with at most one element, and that is a theorem about it.
  `isProp`, truncation (Chapter 3). The price: proofs of proofhood now and then; the `hlevel`
  tactic.
- The same definition both ways: subsets, and equality of two elements of a subset.

## Quotients, functions, and a line called univalence

Draft: Two of Lean's three standard axioms exist because its equality is a data type with one
constructor, and such a type has little to say about functions or about classes of things that
we wish to identify. In AnTT, equality is a path, and paths between functions, and quotients,
can be built instead of assumed. The same construction gives something that Lean's theory
rules out: a path between two types for every equivalence between them. This is univalence.
For program verification it is seldom needed, and this book does not use it. It is worth a
page because it settles, with a proof, what "the same type" means.

Plan:

- `#print axioms` on `funext`, on a proof by `omega`, on a classical one.
- Univalence and proof irrelevance do not live together: why, in one example with `Bool`.
- Booleans as a two-element type that is a set: nothing false about numbers follows.

## Axioms, counted

Plan:

- Lean: `propext`, `Quot.sound`, `Classical.choice`; the compiler axiom behind
  `native_decide`, and what `omega`, `grind` and `bv_decide` use.
- AnTT: none by default; `lem` and `ac` by permission of a project file; Rattle prints each
  one in the verdict.
- An axiom that is false, and what follows. A small demonstration in both.

## How much is trusted

Plan:

- Table with date: lines of kernel, what else is trusted, known soundness problems, outside
  checkers. AnTT's own comparison is unusually frank about itself; quote it, with the remark
  that it is by the authors.
- Native numbers: an extension trusted for speed, in both systems.
- A kernel for AnTT was proved consistent in Lean; what that does and does not say.

## Examples

| File | Harness mode | Shows |
|---|---|---|
| `code/lean/Book/Ch14/Theory.lean` | lean | irrelevance, axioms, quotients |
| `code/antt/src/Ch14.antt` | antt | `isProp`, a quotient, univalence for `Bool` |
| `code/antt/messages/src/ch14_axiom.antt` | antt-message | an axiom that nobody allowed |

> [!IMPORTANT]
> **Open questions.**
>
> - Every number needs a source and a date, and must be checked again before printing.
> - Is Lean's list of axioms used by `grind` and `bv_decide` still what we say in 4.34?
> - Whether to show a soundness bug in detail. A fixed one, from Lean's release notes, would
>   make "kernels have bugs" concrete and fair.
