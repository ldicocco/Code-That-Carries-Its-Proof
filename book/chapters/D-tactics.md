<!-- verified: rattle 3237c14 -->
# Appendix D · Tactics Side by Side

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
closed_numbers : 2 + 3 ≡ 5
closed_numbers = refl
```

```lean
example : 2 + 3 = 5 := rfl
```

## assumption

Finds the goal among the hypotheses. AnTT's version also looks into the fields of a pair or a record, so the Lean proof needs a step more.

```antt
have_it : {A B : Type 0} → A × B → B
have_it h = assumption
```

```lean
example {A B : Prop} (h : A ∧ B) : B := by
  cases h; assumption
```

## rw

Replaces the left side of an equation by the right side. In AnTT `t` is the proof of the goal that results, and `rw e at h` *is* the rewritten hypothesis, a term that you can pass on. `← e` rewrites from right to left in both.

```antt
rewrite_goal : (P : ℕ → Type 0) (a b : ℕ) → a ≡ b → P b → P a
rewrite_goal P a b e h = rw e h

rewrite_fact : (P : ℕ → Type 0) (a b : ℕ) → a ≡ b → P a → P b
rewrite_fact P a b e h = rw e at h
```

```lean
example (P : Nat → Prop) (a b : Nat) (e : a = b) (h : P b) : P a := by
  rw [e]; exact h

example (P : Nat → Prop) (a b : Nat) (e : a = b) (h : P a) : P b := by
  rw [e] at h; exact h
```

## simp

Rewrites with the listed equations until none applies. There is no global set of lemmas in AnTT, so there is no counterpart of a bare `simp`. A list that you use often gets a name: `ruleset laws = (a, b)`.

```antt
rewrite_all : (f : ℕ → ℕ) (n : ℕ) → f (0 + (0 + n)) ≡ f n
rewrite_all f n = simp zero-add
```

```lean
example (f : Nat → Nat) (n : Nat) : f (0 + (0 + n)) = f n := by
  simp only [Nat.zero_add]
```

## omega

Decides linear arithmetic over natural numbers, with `+`, `-`, multiplication by constants, `/` and `%` by constants, `min` and `max`. When it fails it prints values for which the goal would be false, as far as it has read the facts. Extra facts are listed in AnTT, and stated with `have` in Lean.

```antt
linear : (a b c : ℕ) → a ≤ b → b < c → c - a + a ≡ c
linear a b c h k = omega
```

```lean
example (a b c : Nat) (h : a ≤ b) (k : b < c) : c - a + a = c := by
  omega
```

## cc

Congruence closure: everything that follows from equations by replacing equals by equals. Lean's core has it inside `grind`.

```antt
congruence : (f : ℕ → ℕ → ℕ) (a b c d : ℕ) → a ≡ b → c ≡ d → f a d ≡ f b c
congruence f a b c d p q = cc
```

```lean
example (f : Nat → Nat → Nat) (a b c d : Nat) (p : a = b) (q : c = d) :
    f a d = f b c := by
  grind
```

## grind

Combines equations, case distinctions and arithmetic, and uses the lemmas that you list. Neither does induction.

```antt
together : (xs ys : List ℕ) (n : ℕ) → length xs ≡ n → length ys < n
    → length (xs ++ ys) < 2 * n
together xs ys n h k = grind length-append
```

```lean
example (xs ys : List Nat) (n : Nat) (h : xs.length = n) (k : ys.length < n) :
    (xs ++ ys).length < 2 * n := by
  grind
```

## search

Applies hypotheses and listed lemmas backward, up to a limited depth (in AnTT `search L depth 7` raises it).

```antt
by_lemma : (P Q R : ℕ → Type 0) → ((n : ℕ) → P n → Q n) → ((n : ℕ) → Q n → R n)
    → P 7 → R 7
by_lemma P Q R f g h = search
```

```lean
example (P Q R : Nat → Prop) (f : ∀ n, P n → Q n) (g : ∀ n, Q n → R n) (h : P 7) :
    R 7 := by
  solve_by_elim
```

## grind_qf

Splits on the Booleans, enums and options on which the goal depends, and closes the cases by equations and arithmetic. It does not search for lemmas. This is the tactic that you will meet most often in Rattle's proofs, because every `if` in a program becomes such a split.

```antt
unfoldable at_most : Bool → ℕ → ℕ → ℕ
at_most member price limit = cond member limit price

cases : (member : Bool) (price limit : ℕ) → limit ≤ price
    → at_most member price limit ≤ price
unfolding at_most
cases member price limit h = grind_qf
```

```lean
def atMost (member : Bool) (price limit : Nat) : Nat :=
  if member then limit else price

example (member : Bool) (price limit : Nat) (h : limit ≤ price) :
    atMost member price limit ≤ price := by
  cases member <;> simp [atMost, h]
```

## first_of

Tries proofs in turn.

```antt
either_way : (a b : ℕ) → a ≡ b → b ≤ a
either_way a b h = first_of (assumption, omega)
```

```lean
example (a b : Nat) (h : a = b) : b ≤ a := by
  first | assumption | omega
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
pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic
```

It is tried on every goal that has no proof of its own. In Chapter 2 it closes all goals of the right
programs, and prints a counterexample for most of the wrong ones. In Chapter 16 it closes nine goals of
eleven.

`auto` knows about lengths, integers and bounds. For lists, indices and powers there are
larger sets in the same module, `with_lists`, `with_elements` and `with_powers`, and you can
name a `ruleset` of your own that adds the lemmas of your crate. Chapter 7 needs `with_elements` for a
function that reads the last element of a slice and writes it back.
