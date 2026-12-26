<!-- verified: rattle 3237c14 -->
# Chapter 3 · Propositions as Types, Again

A contract in Rattle is a type, and the proof that a function keeps it is a program of
that type. That sentence is either obvious to you or slightly alarming. If it is obvious,
you have worked through *Types, Proofs and Ownership* recently, and you can skim this chapter for the AnTT notation and for the section on the two kinds of "or". If
it is alarming, take your time here, because every later chapter stands on it.

The idea is that a **proposition**, a statement that may or may not hold, can be read as
the type of its evidence. Evidence for "$A$ and $B$" is a pair. Evidence for "if $A$ then
$B$" is a function. Checking whether something *is* evidence for a proposition is then
what a compiler does all day: checking whether an expression has a type. This is the
Curry–Howard correspondence, and TPO's Chapter 10 tells where it comes from. Here we
rebuild it from the start and quickly, one connective at a time, in two languages side by
side: Lean, which you have seen, and AnTT, in which Rattle's proofs are written.

**In this chapter you will learn:**

- how each logical connective becomes a type that you already know
- how to read and write small proofs in AnTT, next to the same proofs in Lean
- why Lean separates propositions from data and AnTT does not, and what that costs
- why "there exists" is stronger in one system than in the other
- why induction is recursion, and why a checker must insist that recursion ends
- why Rust, whose types look so similar, is not a logic, and what a contract adds

## Evidence is data

Start from a question that a program asks all the time: is there enough cash to pay this
bill? The usual answer has type `bool`. A `bool` is one bit. It does not say what it is
about, nor why it is true, and whoever receives it has to remember both. If you pass
`true` to a function that expects an answer to a *different* question, no compiler
notices.

Now suppose that the answer were a value that could not have been made unless the answer
was yes: the change, together with something that shows that bill plus change equals the
cash. The receiver would not have to remember anything. This is what "evidence as data"
means, and you use a weak form of it in Rust whenever you return a parsed value instead of
a flag that says that parsing would succeed.

The step that makes a logic out of this is to do it for *every* proposition:

| Proposition | Evidence for it | Rust | Lean | AnTT |
|---|---|---|---|---|
| $A$ implies $B$ | a function from evidence of $A$ to evidence of $B$ | `fn(A) -> B` | `A → B` | `A → B` |
| $A$ and $B$ | a pair | `(A, B)` | `A ∧ B` | `A × B` |
| $A$ or $B$ | one of the two, and which | `Result<A, B>` | `A ∨ B` | `A ⊎ B` |
| falsity | nothing: there is none | `!` | `False` | `⊥` |
| not $A$ | a function from evidence of $A$ to falsity | `fn(A) -> !` | `¬A` | `¬ A` |
| for all $x$, $P(x)$ | a function that takes $x$ to evidence of $P(x)$ | | `∀ x, P x` | `(x : A) → P x` |
| there is an $x$ with $P(x)$ | an $x$, and evidence of $P(x)$ | | `∃ x, P x` | `(x : A) × P x` |

The last two rows have no entry for Rust. There the *type* of the second part depends on
the *value* of the first, and Rust has no such types. That gap is what this book is about.
The first five rows look as though Rust could play along, and a section at the end of the
chapter explains why it cannot quite.

## Implication is a function

If you have evidence for "$A$ implies $B$" and evidence for $A$, you can conclude $B$.
Logicians call this rule modus ponens. Programmers call it calling a function. In Lean:

```lean
theorem modus {A B : Prop} : (A → B) → A → B :=
  fun f a => f a

theorem chain {A B C : Prop} : (A → B) → (B → C) → A → C :=
  fun f g a => g (f a)
```

and in AnTT, from `code/antt/src/Ch03.antt`:

```antt
modus : {A B : Type 0} → (A → B) → A → B
modus f a = f a

chain : {A B C : Type 0} → (A → B) → (B → C) → A → C
chain f g a = g (f a)
```

The two languages say the same thing in different handwriting. In AnTT a definition is a
**signature**, a name with its type, followed by an equation that defines the name. The
arguments stand on the left of the `=`, as in Haskell. The curly braces mark implicit
arguments, which the checker finds by itself, exactly as in Lean. `Type 0` is the type of
ordinary types, which Lean writes `Type`.

One difference is easy to miss and matters a great deal. Lean's version is about
propositions, `{A B : Prop}`. AnTT's is about types, `{A B : Type 0}`, because AnTT has no
`Prop`. A proposition in AnTT is just a type, and `modus` can be used with `ℕ` for `A` as
well as with an equation. We come back to this below.

`chain` says that implication is transitive, and its proof is function composition. No
idea went into it beyond "what do I have, and what can I apply it to?". Most small proofs
are like this, and AnTT lets you ask that question of the checker: write `?` where you are
stuck, and it prints what you have and what you need. Chapter 4 does so all the time.

## "And" is a pair

Evidence for "$A$ and $B$" is evidence for $A$ together with evidence for $B$. From it you
can get either half:

```lean
theorem and_swap {A B : Prop} : A ∧ B → B ∧ A :=
  fun p => ⟨p.2, p.1⟩
```

```antt
and_swap : {A B : Type 0} → A × B → B × A
and_swap p = (p.1, p.0)
```

AnTT's projections are `.0` and `.1`, as for Rust's tuples, where Lean counts `.1` and
`.2`. If you switch between the two, this will bite you once a day for the first week.

AnTT's `×` is also *flat*, as Rust's tuples are: `A × B × C` is one type with three
fields, `.0`, `.1` and `.2`, and it differs from `A × (B × C)`. In Lean `A ∧ B ∧ C` is a
pair whose second half is a pair. You will meet flat products in every contract, because
the facts that a caller has to prove are collected in one.

## "Or" is a choice, and there are two of them

Evidence for "$A$ or $B$" is evidence for one of the two, along with the information which
one it is. That is an `enum` with two variants. To use it, you have to handle both:

```lean
theorem or_swap {A B : Prop} : A ∨ B → B ∨ A
  | .inl a => .inr a
  | .inr b => .inl b
```

```antt
or_swap : {A B : Type 0} → A ⊎ B → B ⊎ A
or_swap (inl a) = inr a
or_swap (inr b) = inl b
```

`inl` and `inr` stand for "in left" and "in right". An AnTT function may be defined by
several equations, one for each shape of its argument. These are its **clauses**, and they
take the place of `match`.

What if you forget one? Then the claim would be that $A$ follows from "$A$ or $B$", which
is false in general. The checker finds the hole:

```antt
left_of : {A B : Type 0} → A ⊎ B → A
left_of (inl a) = a
```

```text
ch03_a_from_or.antt:7:10: MissingCases: in `left_of`: write the clause `left_of {A = A} {B = B} (std.Logic.inr _) = …`
  no clause covers the case `left_of {A = A} {B = B} (std.Logic.inr _)`, and its index equations do not rule it out
```

An exhaustiveness check, which in Rust protects you from a forgotten variant, is here part
of what makes the logic sound. A missing case is a missing part of an argument.

### May you look at the evidence?

Here is a function that takes evidence for "$A$ or $B$" and returns a number that tells
which side it was:

```antt
which : {A B : Type 0} → A ⊎ B → ℕ
which (inl a) = 0
which (inr b) = 1
```

There is nothing strange about it if you think of `⊎` as an `enum`. Try it in Lean with
`∨`, though, and Lean refuses. Its `A ∨ B` is a **proposition**, a member of `Prop`, and
Lean guarantees that programs cannot look inside the evidence for a proposition. In
return, any two proofs of the same proposition count as equal (**proof irrelevance**), and
proofs can be erased when the program is compiled. If you want a choice that a program can
inspect, you use a different type, `A ⊕ B`:

```lean
def which {A B : Type} : A ⊕ B → Nat
  | .inl _ => 0
  | .inr _ => 1
```

So Lean has two versions of "or", in two different worlds: `∨` for statements and `⊕` for
data. AnTT has two versions as well, in the same world. `A ⊎ B` is the choice that you can
inspect. The other is called `A ∨₁ B`, and it is made from the first by forgetting which
side it was:

```antt
mere_or : {A B : Type 0} → A ⊎ B → A ∨₁ B
mere_or h = ∣ h ∣₁
```

The bars `∣ … ∣₁` wrap a value into its **truncation** `∥ … ∥₁`, a type in which any two
values are equal by construction. From a truncated value you may draw any conclusion that
is itself a mere statement, that is, a type with at most one value. You may not compute a
number that depends on the side:

```antt
which : {A B : Type 0} → A ∨₁ B → ℕ
which (inl a) = 0
which (inr b) = 1
```

```text
ch03_which_of_mere_or.antt:8:8: ConstructorOfWrongType: in `which`: write one of its constructors (`∣◌∣₁`, `Prim.squash₁`), a variable or `_`
  this pattern's constructor `inl` is no constructor of `∥◌∥₁`, the type that is matched on here (`◌∨₁◌ {0, 0} A B`): it belongs to `std.Logic.◌⊎◌`
  `A`, `B` are not in scope here, so what is shown does not paste back as it stands; those that their clause passes over on the left, as `_` or implicit arguments, name there first: `{name = …}`
```

The message says it in its own way: `inl` is no constructor of the type `∥◌∥₁`.

> [!NOTE]
> A type with at most one value is called a **mere proposition**, and AnTT writes `IsProp A`
> for the claim that `A` is one. In Lean, being a proposition is decided by the universe in
> which a type lives. In AnTT it is a property that you prove. An equation between natural
> numbers is a mere proposition, and so is `a ≤ b`. `ℕ` is not one. Chapter 14 compares the
> two designs.

You will meet `∨₁` sooner than you might like, because the library uses it. That an
element occurs in a list, for example, is a mere statement: it does not say where. So
"$x$ occurs in `xs ++ ys`" gives you a truncated choice, "in the left part or in the
right part", and a proof has to respect that.

## "False" is an empty type

`⊥` is a type with no values. If you hold one, you are in a situation that cannot arise,
and anything follows:

```antt
contrapositive : {A B : Type 0} → (A → B) → ¬ B → ¬ A
contrapositive f not_b a = not_b (f a)

anything : {A : Type 0} → ⊥ → A
anything = elim [ ]
```

`anything` is defined by an `elim`, AnTT's `match`, over a type without constructors, so
its list of cases is empty. Rust has the same function: `fn absurd<T>(x: !) -> T { x }`.

"Not $A$" is `A → ⊥`: a way to turn evidence for $A$ into something impossible. With this
reading the proof of `contrapositive` writes itself. Given that $A$ implies $B$, given
that $B$ is impossible, and given some `a`, apply the first to `a` and hand the result to
the second. The Lean version differs in one word, `fun` for the arguments on the left:

```lean
theorem contrapositive {A B : Prop} : (A → B) → ¬B → ¬A :=
  fun f notB a => notB (f a)

theorem anything {A : Prop} : False → A :=
  fun impossible => nomatch impossible
```

Notice what is absent. Nothing here says that a proposition must be true or false. "$A$ or
not $A$" is not provable in general in either system, because its evidence would be a
decision procedure for every statement there is. Lean's library assumes it as a
consequence of an axiom. In AnTT you have to ask for it by name (`Prim.Axiom.lem`), and
Rattle will print it in the verdict of any crate that uses it.

## Quantifiers need types that mention values

So far, everything had a counterpart in Rust. The next two do not.

**"For all"** is a function whose result *type* depends on its argument. In
`(n : ℕ) → P n` the `n` before the arrow is a name for the argument, and the type after
the arrow may use it. **"There is"** is a pair whose second *type* depends on its first
component. Both appear in this statement, "for every $n$ there is an $m$ that equals
$n + n$":

```antt
double : (n : ℕ) → (m : ℕ) × (m ≡ n + n)
double n = (n + n, refl)
```

Read the type aloud: given `n`, a pair of a number `m` and evidence that `m ≡ n + n`. The
proof supplies the number, `n + n`, and then the evidence. `≡` is AnTT's equality, and
`refl` proves that something equals itself. After the first component has been fixed, the
second has to have the type `n + n ≡ n + n`, and `refl` has it. In Lean:

```lean
theorem double (n : Nat) : ∃ m, m = n + n :=
  ⟨n + n, rfl⟩
```

### Getting the witness out

Suppose that for every table there is a waiter who serves it. Then there is a *function*
from tables to waiters that assigns to each table one who serves it. That sounds like the
same statement twice. In AnTT it is:

```antt
choose : {A B : Type 0} {R : A → B → Type 0}
  → ((a : A) → (b : B) × R a b)
  → (f : A → B) × ((a : A) → R a (f a))
choose h = (λ a. (h a).0, λ a. (h a).1)
```

`h` takes a table `a` to a pair of a waiter and evidence that they serve it. The function
that we want returns the first half of that pair, and the evidence is the second half.
There is nothing to choose, since `h` has already chosen.

In Lean the same proof works if the pairs are data, and it fails to go through directly if
they are written with `∃`:

```lean
def chooseData {A B : Type} {R : A → B → Prop}
    (h : (a : A) → { b : B // R a b }) : { f : A → B // ∀ a, R a (f a) } :=
  ⟨fun a => (h a).val, fun a => (h a).property⟩

theorem choose {A B : Type} {R : A → B → Prop}
    (h : ∀ a, ∃ b, R a b) : ∃ f : A → B, ∀ a, R a (f a) :=
  ⟨fun a => (h a).choose, fun a => (h a).choose_spec⟩

/-- info: 'Ch03.chooseData' does not depend on any axioms -/
#guard_msgs in
#print axioms chooseData

/-- info: 'Ch03.choose' depends on axioms: [Classical.choice] -/
#guard_msgs in
#print axioms choose
```

`{ b : B // R a b }` is a subtype, a pair whose first half is data, and `chooseData` needs
no axioms. The statement with `∃` is a proposition, and programs may not look inside its
evidence, so the witness cannot be taken out. `choose` gets one anyway by invoking the
axiom `Classical.choice`, and Lean reports that when it is asked.

This looks like hair-splitting until you write a specification. "There is an index at
which the element stands" can mean that such an index exists, or it can mean that here it
is. The first is enough for a caller who wants to be reassured. The second is needed by a
caller who wants to go there. In Lean you choose by choosing between `∃` and a subtype. In
AnTT, `(i : ℕ) × …` always hands over the index, and you truncate it,
`∥ ((i : ℕ) × …) ∥₁`, when you want to promise no more than existence.

## Induction is recursion

How do you prove something for every natural number? You prove it for zero, and you prove
it for $n + 1$ with the help of the proof for $n$. Written as a program, that is a
recursive function that takes a number and returns evidence:

```antt
unfoldable sum_to : ℕ → ℕ
sum_to zero = 0
sum_to (suc n) = suc n + sum_to n

gauss : (n : ℕ) → sum_to n + sum_to n ≡ n * suc n
unfolding sum_to
gauss zero = refl
gauss (suc n) = omega (gauss n)
```

`sum_to n` adds up the numbers from 1 to `n`, and `gauss` says that twice that sum is
$n(n + 1)$. Its first clause proves the case of zero by computing. In the second clause
the recursive call `gauss n` has the type `sum_to n + sum_to n ≡ n * suc n`. That is the
**induction hypothesis**, obtained by calling the function that we are in the middle of
defining. `omega` finishes the arithmetic from there.

(Two details. `suc n` is $n + 1$. The line `unfolding sum_to` allows this proof to see the
definition of `sum_to`, which AnTT otherwise keeps closed. Chapter 4 explains why.)

The Lean proof has the same skeleton. Its recursive call is `gauss n` too:

```lean
def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + sumTo n

theorem gauss : ∀ n, sumTo n + sumTo n = n * (n + 1)
  | 0 => rfl
  | n + 1 => by
      have ih := gauss n
      simp only [sumTo, Nat.add_mul, Nat.mul_add] at *
      omega
```

You may be more used to the `induction` tactic, which generates the recursion for you.
AnTT has no such tactic. You write the clauses and make the recursive call yourself, and
the tactics only do the work inside a clause. That is less to learn, and it shows more
plainly what induction is.

### Why the recursion must end

If a proof may call itself, what keeps it from assuming what it wants to prove? Nothing in
its *type*:

```antt
everything : {A : Type 0} → A
everything = everything
```

If this were accepted, it would prove every statement, including false ones, and the
checker would be worthless. So the checker demands that each recursive call is on a
*smaller* argument, a part of the one that came in, and it says so:

```text
ch03_a_from_itself.antt:5:14: Unsupported: in `everything`: `everything` refers to a member of its own declaration group here; the sort being declared may occur only as the target of a constructor field, and a function refers to itself only by a structural call
  an application, inside a clause that has split some argument by a constructor pattern, to that constructor's field (its name alone is read as a call only where it is no member of a `mutual` block, begins with implicit arguments, and the clause decides them)
```

A function that searches upward for something fails for the same reason:

```antt
search : ℕ → ⊥
search zero = search zero
search (suc n) = search (suc (suc n))
```

```text
ch03_never_ends.antt:7:15: NotStructural: in `search`: write the pattern's own variable at the argument that gets smaller; if only a size gets smaller, match on an index or an added number that counts it, and pass the smaller number at the call
  the call `search zero` is not structural: at no argument is what it passes a proper part of that argument's own pattern (antt reads the text of the call against the patterns; a blank argument counts as what unification forces, any other blank as the pattern again)
```

Lean has the same rule, and helps more with the cases where the argument that shrinks is
not obvious (`termination_by`). In AnTT you make it obvious, by recursing on an extra
number that counts down, or you use the library's well-founded recursion. In both systems
the rule is about soundness, not about taste.

## Why Rust is not a logic

Now we can say why the Rust column in the first table was only an analogy. In Rust this
function compiles:

```rust
fn everything<A>() -> A {
    everything()
}
```

rustc warns that it recurses for ever and accepts it, and it accepts `panic!()` as a body
without a word. So every Rust type, read as a proposition, has "evidence", and the
correspondence breaks down at the point where it would have to exclude something. What a
Rust signature promises is that *if* the function returns, it returns a value of this
type. That is a useful promise. It is not a proof.

There are two ways to repair this. Lean and AnTT forbid the offending programs: every
function ends, and none panics. That is fine for proofs and hard on programs. A server
should not end, and an allocator may fail.

Rattle keeps two languages instead, and connects them. Programs may loop and panic, as in
Rust. What is claimed *about* a program is a type in AnTT, where nothing loops. The claim
can then include the very properties that Rust's types leave out: `#[total]` on a Rattle
function says that it neither panics nor runs for ever, and somebody has to prove that.

![Rust's types promise something about a value if there is one; a contract is a type in a language where every program ends.](../images/ch03-two-languages.svg)

## Putting it together: change with a receipt

Let us return to the cash. We want a function that takes the amount due and the cash
given, and returns either the change, with evidence that it is right, or evidence that the
cash is short. Look at the type first:

```antt
unfoldable pub pay : (due cash : ℕ)
  → ((change : ℕ) × (due + change ≡ cash)) ⊎ (cash < due)
pay zero cash = inl (cash, omega)
pay (suc due) zero = inr omega
pay (suc due) (suc cash) = elim (pay due cash) [
    inl enough ↦ inl (enough.0, omega (enough.1))
  | inr short ↦ inr (omega short) ]
```

The result is a choice, `⊎`. Its left side is a pair: a number `change` and evidence that
`due + change ≡ cash`. Its right side is evidence that `cash < due`. Nobody can call
`pay` and be left wondering what the answer means, and nobody can implement `pay` by
returning zero every time.

The function walks down both numbers together.

- If nothing is due, the change is all the cash. The evidence is needed for
  `0 + cash ≡ cash`, and `omega` supplies it.
- If something is due and there is no cash, it is short: `0 < suc due`, by `omega`.
- Otherwise there is a cent on both sides. Take it away from both, ask the same question
  about what is left, and look at the answer. If there is change for the smaller amounts,
  the same change is right for the larger ones, and `omega` turns the evidence for the one
  into evidence for the other. If the cash was short, it still is.

This is a program and a proof at once. Its first component computes, and its second is
checked and then no longer needed. The Lean version makes that distinction in the type:
the left side is a subtype, the right side is a proposition, and `⊕'` is the version of
"or" that can hold one of each:

```lean
/-- The change, with evidence that it is right, or evidence that the cash is short. -/
def pay : (due cash : Nat) → { change : Nat // due + change = cash } ⊕' (cash < due)
  | 0, cash => .inl ⟨cash, by omega⟩
  | due + 1, 0 => .inr (by omega)
  | due + 1, cash + 1 =>
    match pay due cash with
    | .inl ⟨change, h⟩ => .inl ⟨change, by omega⟩
    | .inr short => .inr (by omega)
```

As a program, `pay` is terrible. It counts cents one at a time. You would never ship it,
and here is the bridge to the rest of the book: you would write a subtraction and a
comparison in Rattle, and use the *type* of `pay` as their specification. Separating what
is promised from how it is computed is what a contract is for.

## Common confusions

**"A proof of an equation is `true`."** A `Bool` and a proposition are different things. A
`Bool` is a value that some program computed. A proposition is a type, and its proof is a
value of it. A comparison `ltb x y : Bool` and the proposition `x < y` are connected by a
lemma, and you will see that lemma in many Rattle proofs, because an `if` in a program
branches on the first while a contract speaks about the second.

**"`¬ A` means that `A` is false."** It means that evidence for `A` would lead to a
contradiction, which is how one *shows* that `A` is false. The difference matters in one
direction: from `¬ ¬ A` you do not get `A` without a classical axiom.

**"AnTT has no `Prop`, so its proofs exist at run time."** AnTT's terms never run in your
program. In Rattle, contracts and proofs are checked and leave no trace in the executable.
The absence of `Prop` affects how proofs are written, not what is compiled.

**"If it type-checks, the program is right."** If it type-checks, the program has the
type. `which` type-checks, and it would do so just as well with 0 and 1 exchanged. The type
says as much as you put into it, and `ℕ` says very little.

## Summary

- A proposition can be read as the type of its evidence, and a proof as a value of that
  type. Checking a proof is type checking.
- Implication is a function, "and" is a pair, "or" is a tagged choice, falsity is an empty
  type, and "not $A$" is a function into it.
- "For all" and "there is" are functions and pairs whose types mention values. Rust does
  not have them.
- Lean keeps propositions in a universe of their own, `Prop`, whose evidence programs
  cannot inspect. AnTT has one kind of type, and being a mere proposition is something that
  you prove. Its "or" and "exists" therefore come in two versions, one that tells and one
  that is truncated.
- Induction is recursion on a smaller argument. Without the condition "smaller" every
  statement would have a proof.
- Rust's functions may loop and panic, so its types are promises about results and not
  proofs. Rattle leaves programs as they are and puts the logic beside them.

## Exercises

1. Prove in AnTT that `A × (B ⊎ C)` implies `(A × B) ⊎ (A × C)`, and the converse. Then do
   it with `∨₁` for `⊎`. One of the two directions now fails for an arbitrary type `A`.
   Which one, and what must you assume about `A`?
   *Hint:* `∥∥₁_map` from `std.Logic` takes a truncated value and a function. For the other
   direction, `∥∥₁_rec` is built in, and its first argument is a proof that the result is a
   mere proposition. The tactic `hlevel` can assemble it from a hypothesis `IsProp A`, and
   tells you when it cannot.
2. Which of these are provable for all `A` and `B` without axioms: `A → ¬ ¬ A`,
   `¬ ¬ A → A`, `¬ ¬ ¬ A → ¬ A`, `¬ (A × B) → (¬ A) ⊎ (¬ B)`?
   *Hint:* two of them. For each, write the type out with `→ ⊥` and count what you can
   apply to what.
3. Change `pay` so that it returns the change as a number of 5-cent coins with a remainder
   below 5. Write only the type.
   *Hint:* you need a product of two numbers and two pieces of evidence, and `×` is flat.
4. In the Lean version of `pay`, replace the subtype by `∃ change, due + change = cash` and
   `⊕'` by `∨`. Does the definition still work? Can you still write a function that prints
   the change?
   *Hint:* try `match` on the result inside a function that returns a `String`, and look for
   the word "eliminate" in Lean's message.
5. Write a Rust `enum Payment { Change(u32), Short }` and a function `pay` with this
   result. List what a caller of the AnTT version knows that a caller of the Rust version
   does not. Which of these facts could you express in Rust with a newtype?
   *Hint:* a newtype whose only constructor checks a condition can carry a fact about one
   value. The fact here relates three.
