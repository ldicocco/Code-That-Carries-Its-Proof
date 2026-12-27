<!-- verified: rattle 3237c14 -->
# Tactics Side by Side

A tactic searches for a proof so that you do not have to write it. This appendix lists
those that the book uses, with a small example of each in AnTT (`code/antt/src/AppD.antt`)
and in Lean (`code/lean/Book/AppD/Tactics.lean`). Chapter 15 compares how they work.

Two differences hold for the whole list.

- **AnTT's tactics are terms.** They stand where a proof is expected and take their lemmas
  as one argument, in parentheses when there are several: `grind (a, b)`. Lean's stand in a
  `by` block and change the goal step by step.
- **AnTT's tactics know what you list and what is in reach.** An import never changes what
  a tactic can do. In Lean, `simp` and `grind` also use lemmas that a library has marked.

## At a glance

| Job | AnTT | Lean 4 |
|---|---|---|
| both sides compute alike | `refl` | `rfl` |
| it is a hypothesis | `assumption` | `assumption` |
| replace equals, once | `rw e t`, `rw e at h` | `rw [e]`, `rw [e] at h` |
| replace equals, until done | `simp L` | `simp only [L]` |
| linear arithmetic | `omega L` | `omega` |
| follows from equations | `cc L` | `grind`, or `simp [*]` |
| equations, cases and arithmetic | `grind L` | `grind [L]` |
| chain lemmas backward | `search L` | `solve_by_elim [L]` |
| split the cases of the code | `grind_qf L` | `cases` and `simp`, `split` |
| try alternatives | `first_of (a, b)` | `first \| a \| b` |
| induction | clauses with a recursive call | `induction x with` |
| introduce an argument | on the left of `=`, or `λ x.` | `intro x` |
| split a goal into parts | a tuple or `record { … }` | `constructor` |
| give the witness | `(w, p)` | `exists w`, `⟨w, p⟩` |
| a fact on the way | `let h : A = p in …` | `have h : A := p` |
| polynomial identities | a solver in `lib/solver` | `ring` (Mathlib) |
| evaluate a decision | `refl` on a `Dec` | `decide` |
| machine words, by a SAT solver | | `bv_decide` |
| what did the search use? | `antt nf FILE NAME` prints the term | `simp?`, `grind?`, `#print` |

The rows for polynomials and decisions show gaps. AnTT has no `ring`, and Lean's core has none either: the book's
Lean code avoids Mathlib, and multiplies out with `Nat.mul_add` before it calls `omega`.


## refl

Proves `a ≡ b` when both sides compute to the same term. In AnTT, closed definitions and native operations on variables stop the computation.

```antt
{{#include ../../code/antt/src/AppD.antt:refl}}
```

```lean
{{#include ../../code/lean/Book/AppD/Tactics.lean:refl}}
```

## assumption

Finds the goal among the hypotheses. AnTT's version also looks into the fields of a pair or a record, so the Lean proof needs a step more.

```antt
{{#include ../../code/antt/src/AppD.antt:assumption}}
```

```lean
{{#include ../../code/lean/Book/AppD/Tactics.lean:assumption}}
```

## rw

Replaces the left side of an equation by the right side. In AnTT `t` is the proof of the goal that results, and `rw e at h` *is* the rewritten hypothesis, a term that you can pass on. `← e` rewrites from right to left in both.

```antt
{{#include ../../code/antt/src/AppD.antt:rw}}
```

```lean
{{#include ../../code/lean/Book/AppD/Tactics.lean:rw}}
```

## simp

Rewrites with the listed equations until none applies. There is no global set of lemmas in AnTT, so there is no counterpart of a bare `simp`. A list that you use often gets a name: `ruleset laws = (a, b)`.

```antt
{{#include ../../code/antt/src/AppD.antt:simp}}
```

```lean
{{#include ../../code/lean/Book/AppD/Tactics.lean:simp}}
```

## omega

Decides linear arithmetic over natural numbers, with `+`, `-`, multiplication by constants, `/` and `%` by constants, `min` and `max`. When it fails it prints values for which the goal would be false, as far as it has read the facts. Extra facts are listed in AnTT, and stated with `have` in Lean.

```antt
{{#include ../../code/antt/src/AppD.antt:omega}}
```

```lean
{{#include ../../code/lean/Book/AppD/Tactics.lean:omega}}
```

## cc

Congruence closure: everything that follows from equations by replacing equals by equals. Lean's core has it inside `grind`.

```antt
{{#include ../../code/antt/src/AppD.antt:cc}}
```

```lean
{{#include ../../code/lean/Book/AppD/Tactics.lean:cc}}
```

## grind

Combines equations, case distinctions and arithmetic, and uses the lemmas that you list. Neither does induction.

```antt
{{#include ../../code/antt/src/AppD.antt:grind}}
```

```lean
{{#include ../../code/lean/Book/AppD/Tactics.lean:grind}}
```

## search

Applies hypotheses and listed lemmas backward, up to a limited depth (in AnTT `search L depth 7` raises it).

```antt
{{#include ../../code/antt/src/AppD.antt:search}}
```

```lean
{{#include ../../code/lean/Book/AppD/Tactics.lean:search}}
```

## grind_qf

Splits on the Booleans, enums and options on which the goal depends, and closes the cases by equations and arithmetic. It does not search for lemmas. This is the tactic that you will meet most often in Rattle's proofs, because every `if` in a program becomes such a split.

```antt
{{#include ../../code/antt/src/AppD.antt:cases}}
```

```lean
{{#include ../../code/lean/Book/AppD/Tactics.lean:cases}}
```

## first_of

Tries proofs in turn.

```antt
{{#include ../../code/antt/src/AppD.antt:first_of}}
```

```lean
{{#include ../../code/lean/Book/AppD/Tactics.lean:first_of}}
```


## The rest of AnTT's tactics

- **`grw L t`** rewrites with a relation that is not equality, such as `≤`. It needs the
  relation's transitivity in the list, and a lemma for each function that it goes under.
- **`hlevel L`** proves that a type is a mere proposition (`IsProp`) or a set (`IsSet`) from
  its parts. Lean needs no such tactic, because `Prop` settles the question (Chapter 14).
- **`reify`** turns a goal into data for a solver that was written and proved in AnTT.
- **`only`** in front of a list keeps out the hypotheses in reach: `omega only (h)`.

## Rattle's default tactic

Rattle tries a tactic on each goal for which you have not given a proof. A crate chooses it
in `proofs/Lib.antt`:

```antt
{{#include ../../code/rattle/ch02_max/proofs/Lib.antt:3:3}}
```

It is tried on every goal that has no proof of its own. In Chapter 2 it closes all goals of the right
programs, and prints a counterexample for most of the wrong ones. In Chapter 16 it closes nine goals of
eleven.

`auto` knows about lengths, integers and bounds. For lists, indices and powers there are
larger sets in the same module, `with_lists`, `with_elements` and `with_powers`, and you can
name a `ruleset` of your own that adds the lemmas of your crate. Chapter 7 needs `with_elements` for a
function that reads the last element of a slice and writes it back.
