<!-- verified: rattle 3237c14 -->
# Chapter 4 · AnTT for Lean Readers

AnTT is the proof assistant that Rattle is built around. Contracts are written in it,
proofs are written in it, and its checker decides whether a crate builds. You will read
far more AnTT than you write, especially if an agent writes the proofs, so the aim of this
chapter is that you can open a `specs/` folder and understand every line.

If you have seen some Lean, you know most of it already. Both languages have dependent
functions, inductive types, records, implicit arguments and instance arguments. The
differences are in the surface syntax, which follows Agda, in the way proofs are written,
which is as terms and not as scripts, and in one design decision that surprises everybody:
in AnTT a definition is closed until you ask for it to be opened.

The chapter takes one lemma, about the sum of a list that was put together from two, from
a hole to a finished proof. On the way it introduces what you need to read the rest of the
book. Appendix C is the dictionary to keep beside you, and Appendix D does the same for
tactics.

**In this chapter you will learn:**

- how an AnTT project is laid out, and which commands you need
- how to read signatures, clauses, records and data types
- how to work with holes and read the goals that AnTT prints
- why most definitions do not unfold, and how to open one
- how tactics work when they are terms, and what the common ones do
- the mistakes that everyone makes in the first hour, with the messages that they produce

## A project, a file, a command

An AnTT library is a folder with an `antt-project.json` and a `src/` that has a root
module, `src/Lib.antt`. This is the project file of this book:

```json
{
  "name": "book",
  "mounts": {"std": "/opt/antt/lib", "native": "/opt/antt/lib/native"},
  "native-extensions": ["nat"]
}
```

`mounts` gives names to the libraries that the project uses: `std`, the standard library,
and `native`, the laws of machine-friendly numbers. The extension `nat` switches on fast
arithmetic on those. The paths are those of the book's Docker image (Appendix A). The root
module lists its children:

```antt
-- The proofs of the book, one module per chapter or appendix.
pub mod Ch03
pub mod Ch04
pub mod Ch05
pub mod Ch05Vect
pub mod Ch06
pub mod Ch06Unary
pub mod Ch14
pub mod Ch15
pub mod Ch16
pub mod AppD
pub mod Ch19
```

`mod` and `pub` mean what they mean in Rust. A file that no `mod` line reaches is not part
of the library, and AnTT will tell you so. Compare Lean, where a file is a module as soon
as somebody imports it.

You need three commands to begin with:

| Command | What it does | In Lean |
|---|---|---|
| `antt check src` | checks the library; the exit status is 0 only if no hole and no error is left | `lake build` |
| `antt check --allow-holes src/Ch04.antt` | checks one file and prints the goals of its holes | the editor's goal view |
| `antt nf src/Ch04.antt name` | prints the normal form of a definition | `#reduce name` |

There is no `#eval` and no `#check` inside a file. You ask from outside.

## The first definition

Here is the sum of a list of natural numbers, in Lean and then in AnTT:

```lean
def sum : List Nat → Nat
  | [] => 0
  | x :: rest => x + sum rest
```

```antt
unfoldable pub sum : List ℕ → ℕ
sum [] = 0
sum (x ∷ rest) = x + sum rest
```

Read the AnTT version from the top.

- The first line is the **signature**: marks, a name, a colon and a type. `pub` makes the
  name visible to other modules. `unfoldable` allows other modules to look inside, and we
  will come to that.
- The other two lines are **clauses**. Each is an equation, with patterns on the left and a
  value on the right. The name is repeated in each, where Lean has a bar.
- `[]` and `◌∷◌` are the constructors of `List`. The dotted circle `◌` marks the place of an
  argument in the name of an operator. `◌∷◌` is the name of the operator, and `x ∷ rest`
  uses it.

The numbers and lists do not come from nowhere. A file begins with its imports, and they
name everything that they bring in:

```antt
from Prim.Native.Nat use ℕ, ◌+◌, ◌*◌
from std.List use List, [], ◌++◌, ◌∷◌
from std.Path use ap, sym, ◌≡◌
```

Even `+` has to be imported, and so has equality. This is tedious to write and pleasant to
read, because you can always find out where a name comes from. AnTT warns about an import
that is not used, and when a name is missing it often prints the line to add.

Three habits of the notation deserve a warning.

**Spaces matter.** A name in AnTT is any run of characters without spaces and brackets. So
`n+n` is a name, and probably not one that exists:

```text
ch04_spaces.antt:7:11: Scope: `n+n` is not in scope: it was read as one name; if the `+` in it belongs to the operator in scope, write `n + n` (in `twice`)
```

This freedom is used a great deal. `suc-le-suc`, `le_refl` and even `r<g` are names.

**There is only Unicode.** `→`, `λ`, `×`, `≡` have no ASCII spelling. Your editor needs an
input method, and Lean's will do, since it knows all of these. A function is
`λ x. x + 1`, with a dot where Lean has `=>`.

**There are two kinds of natural numbers.** `std.Nat` has the textbook type, with `zero`
and `suc`, and a number is as long as its value. `Prim.Native.Nat` has the same
constructors, stores numbers as machine words and big integers, and computes with them
quickly. Rattle's contracts use the native ones, and so does this book. If AnTT tells you
that `ℕ` is not `ℕ`, look at your imports.

## Implicit arguments, levels, instances

A generic function has its type arguments in braces:

```antt
map {ℓ κ} : {A : Type ℓ} {B : Type κ} → (A → B) → List A → List B
map f [] = []
map f (x ∷ rest) = f x ∷ map f rest
```

The braces after the name bind **universe levels**. A type such as `ℕ` lives in `Type 0`,
`Type 0` itself lives in `Type 1`, and so on, so that no type contains itself. A
definition that should work at every level takes levels as parameters, and `ℓ` and `κ` are
the customary letters. Lean writes `universe u v` and infers most of this. In AnTT you
write it, but you rarely need to think about it: Rattle's proofs pass one `{𝓁}` along, and
the rest is filled in.

In calls you leave the implicit arguments out. If AnTT cannot find one, it says which and
shows how to write it, by name: `map {A = ℕ} f xs`.

**Instance arguments** stand in double braces `⦃ ⦄` and are found by a search among the
definitions that are marked `instance`. This is Lean's `[ ]`, without a separate notion of
class. A class is just a record:

```antt
record Priced (A : Type 0) : Type 0 where
  cents : A → ℕ

instance line_priced : Priced Line
line_priced = record { cents = amount }

cost : {A : Type 0} ⦃p : Priced A⦄ → List A → ℕ
cost ⦃p⦄ [] = 0
cost ⦃p⦄ (x ∷ rest) = p.cents x + cost rest
```

```lean
structure Line where
  price : Nat
  quantity : Nat

class Priced (A : Type) where
  cents : A → Nat

instance : Priced Line where
  cents line := line.price * line.quantity

def cost {A : Type} [Priced A] : List A → Nat
  | [] => 0
  | x :: rest => Priced.cents x + cost rest
```

In Rust terms, `Priced` is a trait, the instance is its `impl`, and `cost` is generic with
a trait bound. TPO's Chapter 14 describes the translation of the one into the other. Here
you can watch the dictionary being passed: `p` is an ordinary argument, and `p.cents` is
an ordinary field.

## Records and data types

`Line`, which the last example used, is a record, and a value of it is written with all its
fields:

```antt
pub record Line : Type 0 where
  pub price : ℕ
  pub quantity : ℕ

amount : Line → ℕ
amount line = line.price * line.quantity

coffees : Line
coffees = record { price = 250; quantity = 2 }
```

Fields are read with a dot, without spaces. `record r { quantity = 3 }` is a copy of `r`
with one field changed. You will see records everywhere in Rattle: for each function the
compiler generates a record type whose fields are the facts to be proved, and a proof is a
value of that type.

A data type lists its constructors with their types:

```antt
data Payment : Type 0 where
  cash : (given : ℕ) → Payment
  card : Payment

given_or : Payment → ℕ → ℕ
given_or (cash given) _ = given
given_or card due = due
```

Instead of clauses you can use `elim`, which corresponds to `match` and can stand inside
an expression:

```antt
given_or' : Payment → ℕ → ℕ
given_or' payment due = elim payment [ cash given ↦ given | card ↦ due ]
```

Between the brackets, `↦` separates a pattern from its value, and `|` separates the cases.
What stands after `elim` is a name or an expression in parentheses. Without a scrutinee,
`elim [ … ]` is a function that expects one.

## A lemma, from a hole to a proof

We now prove that the sum of two lists that were joined is the sum of their sums. Start by
writing the statement, the two cases, and a hole in each:

```antt
sum_append : (xs ys : List ℕ) → sum (xs ++ ys) ≡ sum xs + sum ys
unfolding sum
sum_append [] ys = ?empty
sum_append (x ∷ xs) ys = ?more
```

A hole is a `?`, with a name if you like. `antt check --allow-holes` prints what it knows
about each:

```text
ch04_goals.antt:11:20: goal ?empty in `sum_append`
    ys : List ℕ
    unfolding sum
  ⊢ sum ([] ++ ys) ≡ sum [] + sum ys  (computed: sum ys ≡ 0 + sum ys)  (`sum ys` computes no further: `sum` matches on `ys`)
ch04_goals.antt:12:26: goal ?more in `sum_append`
    x : ℕ
    xs : List ℕ
    ys : List ℕ
    unfolding sum
  ⊢ sum (x ∷ xs ++ ys) ≡ sum (x ∷ xs) + sum ys  (computed: x + sum (xs ++ ys) ≡ x + sum xs + sum ys)  (`xs ++ ys` computes no further: `◌++◌` matches on `xs`; `sum ys` computes no further: `sum` matches on `ys`)
```

This is the same display that Lean shows in the editor. Above the turnstile `⊢` stands
what you have, below it what you need. AnTT adds two things that Lean does not. After
`(computed: …)` it repeats the goal with every call computed as far as it will go, and that
is usually the line to look at. After that it tells you why some calls did not go further:
"`xs ++ ys` computes no further: `◌++◌` matches on `xs`".

The first goal, computed, is `sum ys ≡ 0 + sum ys`. That is arithmetic. The second is

$$
x + \mathit{sum}(xs \mathbin{+\!\!+} ys) \;=\; x + \mathit{sum}\,xs + \mathit{sum}\,ys
$$

and here we need the lemma for the shorter list. In Lean you would say `induction xs with`
and get a hypothesis `ih`. In AnTT the hypothesis is a recursive call:
`sum_append xs ys` has the type `sum (xs ++ ys) ≡ sum xs + sum ys`. With that fact, the
goal is arithmetic as well:

```antt
pub sum_append : (xs ys : List ℕ) → sum (xs ++ ys) ≡ sum xs + sum ys
unfolding sum
sum_append [] ys = omega
sum_append (x ∷ xs) ys = omega (sum_append xs ys)
```

`omega` proves statements of linear arithmetic, as in Lean, and it takes a list of extra
facts as its argument. For comparison:

```lean
theorem sum_append (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => simp only [List.cons_append, sum, ih]; omega
```

The two proofs have the same content. The Lean proof is a script that transforms a goal.
The AnTT proof is a pair of equations whose right-hand sides are terms, and one of the
terms happens to be found by a tactic.

## Tactics are terms

That last remark is the main difference in the daily work. In Lean, `by` opens a mode with
a state, and each tactic changes the state. In AnTT there is no such mode. A tactic is an
expression that stands where a proof is expected, looks at the type that is expected there,
and is replaced by the proof that it finds.

| AnTT | What it proves | Closest in Lean |
|---|---|---|
| `omega h` | linear arithmetic over `ℕ`, with the hypotheses in reach and `h` | `omega` |
| `rw e t` | the goal after rewriting with the equation `e`, by `t` | `rw [e]; exact t` |
| `simp (a, b)` | the goal by rewriting with exactly these equations | `simp only [a, b]` |
| `grind (a, b)` | combines equations, cases and arithmetic | `grind [a, b]` |
| `search (a, b)` | applies hypotheses and the listed lemmas | `solve_by_elim [a, b]` |
| `assumption` | something that is already in the context | `assumption` |

Lemmas are always listed. There is no global set of `simp` lemmas that grows when you
import a module, so a proof does not change its meaning because of an import. More than one
lemma goes into parentheses. Without them, `omega a b` is `omega a` applied to `b`, and the
message about that is confusing the first time.

When a tactic fails, it says what it understood. Here is a claim that is false, because
subtraction on natural numbers stops at zero:

```antt
back : (r g : ℕ) → r + (g - r) ≡ g
back r g = omega
```

```text
ch04_tactic.antt:8:12: TacticRefused: in `back`: `omega`: the goal does not follow from what it read. All of that holds, and the goal fails, at `r` = 1, `g` = 0, `g - r` = 0. It read 0 hypotheses about numbers, and split 1 time(s), of which this is one case. A fact that it needs may stand in no hypothesis: hand it over in the list, `omega h`
  `grind` with the same list may prove it: it also splits on the premise of a hypothesis, opens more records and compares products by their factors
```

Look for the values. "The goal fails at `r` = 1, `g` = 0" is a counterexample, and it tells
you that the hypothesis `r ≤ g` is missing. Read this message carefully whenever you get
it. Either you have forgotten to pass a fact, or the claim is wrong.

For steps that you want to show, there is a notation for chains of equations:

```antt
swap_ends : (a b c : ℕ) → a + b ≡ c → c + b ≡ a + (b + b)
swap_ends a b c h =
  c + b
  ≡⟨ ap (λ t. t + b) (sym h) ⟩ a + b + b
  ≡⟨ omega ⟩ a + (b + b) ∎
```

```lean
theorem swap_ends (a b c : Nat) (h : a + b = c) : c + b = a + (b + b) :=
  calc c + b = a + b + b := by rw [h]
    _ = a + (b + b) := by omega
```

Between `≡⟨` and `⟩` stands the reason for a step, and `∎` ends the chain. `sym h` is `h`
read from right to left, Lean's `h.symm`, and `ap f e` applies a function to both sides of
an equation, Lean's `congrArg f e`.

## Definitions are closed

Now for the surprise. In Lean this works:

```lean
def twice (n : Nat) : Nat := n + n

theorem twice_is (n : Nat) : twice n = n + n := rfl
```

`rfl` proves that `twice n` and `n + n` are the same, because Lean unfolds `twice` when it
compares them. Here is the same thing in AnTT:

```antt
twice : ℕ → ℕ
twice n = n + n

twice_is : (n : ℕ) → twice n ≡ n + n
twice_is n = refl
```

```text
ch04_shut.antt:11:14: TypeMismatch: in `twice_is`: write the line `unfolding twice` under the signature, as its one such line: a trial run with it got past this refusal
  `omega` may prove what is wanted; `omega h` also reads a term `h`
  `twice` does not unfold here: if the body needs it, name it on an `unfolding` line under this declaration's signature (in a `mutual` block: first inside the block; a definition unfolds by itself only if it is marked `abbrev` and unfolds nothing itself; a line can name it in its own module and those below it, and everywhere if it is marked `unfoldable`)
  expected type `twice n ≡ n + n`, but this has type `twice n ≡ twice n`
ch04_shut.antt:10:1: note: a trial run of this declaration was admitted by the kernel. (in `twice_is`)
  That run had the line `unfolding twice` under its signature.
  antt tried what this refusal may wait on.
  Nothing of the trial is kept: the declaration stays refused until the line is written.
  Added: `twice` (`messages.ch04_shut.twice`).
  These suffice; fewer may do.
  Each added name stands on that line as this file can write it there.
```

The checker knows what `twice` is. It declines to use it, because the declaration did not
ask, and it even tried out what would happen if it had and tells you the line to add:

```antt
twice : ℕ → ℕ
twice n = n + n

twice_even : (n : ℕ) → twice n ≡ 2 * n
unfolding twice
twice_even n = omega
```

Every definition is closed in this way unless it says otherwise. There are three degrees:

| Mark | Meaning | Lean's nearest |
|---|---|---|
| none | closed; opened with `unfolding f` in its own module and below | `@[irreducible] def` |
| `unfoldable` | the same, and other modules may open it too | a `def` that you `unfold` |
| `abbrev` | always open | `abbrev` |

Why would anyone design it like this? Because the alternative does not scale. If a proof
may see through every definition, it can depend on how something is *computed* without
saying so. Change the implementation, keep its behavior, and proofs elsewhere break. You
know this argument from Rust: it is the one for private fields. A closed definition has an
interface, which is its type and the lemmas about it, and `unfolding` is a visible request
to go behind it. It also keeps the checker fast, since it never unfolds a large definition
by accident.

There is a practical consequence for reading specifications. When a contract mentions
`specs.larger x y`, look at how `larger` is marked. As an `abbrev` it is a shorthand that
every proof sees through. As a closed definition it is a new notion, and what matters are
the lemmas about it.

### Numbers do not compute at variables

A related surprise concerns the native numbers. `2 + 3 ≡ 5` holds by `refl`, since closed
numbers compute. With a variable, they do not, on either side:

```antt
add_zero : (n : ℕ) → n + 0 ≡ n
add_zero n = refl

zero_add : (n : ℕ) → 0 + n ≡ n
zero_add n = refl
```

```text
ch04_zero_add.antt:8:14: TypeMismatch: expected type `n + 0 ≡ n`, but this has type `n + 0 ≡ n + 0` — `omega` may prove what is wanted; `omega h` also reads a term `h` (in `add_zero`)
ch04_zero_add.antt:11:14: TypeMismatch: expected type `0 + n ≡ n`, but this has type `0 + n ≡ 0 + n` — `omega` may prove what is wanted; `omega h` also reads a term `h` (in `zero_add`)
```

In Lean `n + 0 = n` is true by `rfl` and `0 + n = n` is not, and you may have spent an
afternoon on that asymmetry once. With AnTT's native numbers you use `omega` for both and
stop thinking about it. (With the unary numbers of `std.Nat` the asymmetry is the same as
in Lean.)

## Putting it together: what a file tells you

With this much you can read a specification. The following lines are from the module that
Chapter 16 is about, and they state what it means to split a bill fairly:

```antt
pub record Fair (total guests : ℕ) (shares : List ℕ) : Type 0 where
  pub count : length shares ≡ guests
  pub exact : sum shares ≡ total
  pub close : (a b : ℕ) → Mem a shares → Mem b shares → a ≤ b + 1
```

It is a record in `Type 0` with three parameters. `count` and `exact` are equations. The
third field is a function: for any `a` and `b`, given evidence that `a` occurs in the list
and evidence that `b` does, it returns evidence that `a ≤ b + 1`. Compare it with the Lean
version in Chapter 1, and you will find the same three lines, with `Mem a shares` for
`a ∈ shares`.

When you open an AnTT file that you have not written, this order works well:

1. **The `use` lines.** Which numbers, which equality, which vocabulary?
2. **The `pub` signatures.** They are the interface. In a file of proofs, the bodies are
   the checker's business.
3. **The definitions that the signatures mention**, down to things that you know.
4. **The word `axiom`,** and the list `"axioms"` in the project file. Neither should be
   there without a reason.

What you do not have to read are the right-hand sides of proofs. That is the bargain of
Chapter 1, and it applies here for the first time.

## Common confusions

**"`refl` should work here."** `refl` proves an equation whose two sides compute to the same
thing. A closed definition, or a native operation on a variable, stops the computation. Use
`unfolding`, or a tactic.

**"The tactic is broken: it ignores my second lemma."** Put the lemmas into parentheses,
with commas.

**"`p.1` is the first component."** It is the second. AnTT counts from zero.

**"I will use `=`."** `=` defines, `≡` states. `a = b` in a type is a syntax error.

**"There is no `match`, so I need a helper function."** `elim` does it, inline. A helper is
needed when the goal has to change with the case, and AnTT says so when it happens.

**"A `_` is a hole."** `_` asks AnTT to find the term by itself. `?` asks it to tell you
about the gap.

## Summary

- An AnTT library is a folder with a project file and a module tree. `antt check src` is
  the verdict, and `antt check --allow-holes FILE` is the working command.
- A definition is a signature and clauses. Everything is imported by name, operators need
  spaces, and tuples count from zero.
- Holes show the context and the goal, and then the goal as far as it computes.
- Induction is a recursive call that you write. Tactics are terms that prove the type
  expected of them, with the lemmas that you list.
- Definitions are closed unless marked `abbrev`. `unfolding f` opens one for one
  declaration. The reason is the one for private fields.
- To review a file, read its imports and its public signatures.

## Exercises

1. Prove `sum (xs ++ ys) ≡ sum (ys ++ xs)`.
   *Hint:* you do not need a new induction. Use `sum_append` twice and `omega`.
2. Define `count : List ℕ → ℕ` and prove that `count (xs ++ ys) ≡ count xs + count ys`.
   Start with a hole in each clause, and compare the computed goals with those in this
   chapter.
   *Hint:* copy `sum_append` and replace one word. Then ask yourself what general statement
   both lemmas are instances of.
3. Remove the line `unfolding sum` from `sum_append` and check the file. Which of the two
   clauses fails, and what does the message suggest?
   *Hint:* the note at the end of the message describes an experiment that AnTT made.
4. `back` in this chapter is false. Add the hypothesis that makes it true, and prove it.
   *Hint:* the hypothesis is an argument of the function. `omega` reads it without being
   told.
5. Translate to AnTT: `theorem t (xs : List Nat) (h : xs ≠ []) : 0 < xs.length`.
   *Hint:* `◌≢◌` and the native `length` are in `std.Logic` and `native.List`. In the case
   of the empty list, `h refl` is evidence of `⊥`.
6. Open one of the files in Rattle's `library/core/specs`. Read only the `pub` signatures
   and write down, in a sentence each, what three of them say.
   *Hint:* begin with a file whose name you understand.
