<!-- verified: rattle 3237c14 -->
# Chapter 14 · Two Kernels, Two Theories

On 25 July 2026 somebody published a proof that the Collatz conjecture is false. The conjecture
says that a certain simple game with numbers always ends at 1. It has been open for almost ninety
years, and hardly anybody believes that it is false. The proof was a file for Lean. It had been
produced with the help of AI, it contained no `sorry`, and Lean accepted it. So did a week-old
version of the best-known independent checker.

It took three days to find out why. Somebody reduced the file to a few lines that prove `False`,
which made clear that the fault was not in number theory. In one corner of Lean's kernel, where
data types are nested in one another, an argument was put aside and never checked. The repair was
ready one hour after the report. The conjecture is as open as before.

This story is the best answer to a question that you may have asked yourself since Chapter 1. We
said that nobody has to trust the author of a proof, because a checker reads it. But why trust the
checker? It is a program too. The honest answer has several parts: which piece of the checker must
be right, how large it is, what logic it follows, who else has looked, and what happens when it is
wrong all the same. This chapter goes through them for Lean and for AnTT. The two agree on nearly
everything that this book has used so far. Where they differ, you learn which of the rules that
you take for granted are choices.

**In this chapter you will learn:**

- what a kernel checks, and why everything around it may be wrong
- why Lean has a special sort for propositions and AnTT has none, and what each gains
- how each system makes two different things equal, by axiom or by construction
- what it can mean for two *types* to be equal, and why Lean cannot have that
- how to ask a proof which axioms it rests on, and how to read the answer
- what is trusted in each system, and how to get a second opinion

## The small part and the large part

A proof assistant is a large program. Lean has some 219,000 lines and AnTT more than 500,000, by
the count in AnTT's documentation. Most of that searches, guesses, fills in what you left out and
formats error messages. Programs of this size have bugs, and it would be hopeless to rely on every
line.

The way out is old, and it carries the name of N. G. de Bruijn. Let the large part produce a
complete proof, in a simple language, and let a small program check that. If the small program is
right, then the large one can do no harm. The worst that it can do is fail to find a proof. The
small part is called the **kernel**.

![Whatever writes the term, only the kernel decides.](../images/ch14-kernels.svg)

### A kernel in thirty lines

The idea is best seen in a kernel that you can read in one go. Here is one in Rust, for a logic
that has only implication. A proposition is a name or an implication, and there are three ways to
prove something:

```rust
#[derive(Clone, PartialEq, Eq)]
enum Prop {
    Atom(&'static str),
    Implies(Rc<Prop>, Rc<Prop>),
}

#[derive(Clone)]
enum Proof {
    /// The assumption with this number, counted from the outermost.
    Assumed(usize),
    /// Assume a proposition, and prove something with it.
    Assume(Prop, Rc<Proof>),
    /// From a proof of `a → b` and a proof of `a`: `b`.
    Apply(Rc<Proof>, Rc<Proof>),
}
```

You know this language. It is the lambda calculus of Chapter 3: a variable, a function, a call.
The kernel is its type checker:

```rust
/// What `proof` proves under the assumptions `known`, or `None` if it is no proof.
fn check(known: &mut Vec<Prop>, proof: &Proof) -> Option<Prop> {
    match proof {
        Proof::Assumed(n) => known.get(*n).cloned(),
        Proof::Assume(a, body) => {
            known.push(a.clone());
            let b = check(known, body);
            known.pop();
            Some(implies(a.clone(), b?))
        }
        Proof::Apply(f, x) => match check(known, f)? {
            Prop::Implies(a, b) if check(known, x)? == *a => Some((*b).clone()),
            _ => None,
        },
    }
}
```

An assumption proves what was assumed. To prove `a → b`, assume `a` and prove `b`. From `a → b`
and `a` follows `b`, provided that the two `a`s are the same. That is the whole logic.

Now we need somebody who writes proofs. Let us take the worst author that we can think of, one who
knows nothing and tries every term that can be written down:

```rust
/// Every term with `size` nodes, sensible or not. It assumes only propositions in `parts`.
fn guesses(size: usize, depth: usize, parts: &[Prop]) -> Vec<Proof> {
    if size == 1 {
        return (0..depth).map(Proof::Assumed).collect();
    }
    let smaller = |size, depth| guesses(size, depth, parts).into_iter().map(Rc::new);
    let mut all = Vec::new();
    for body in smaller(size - 1, depth + 1) {
        all.extend(
            parts
                .iter()
                .map(|a| Proof::Assume(a.clone(), Rc::clone(&body))),
        );
    }
    for left in 1..size - 1 {
        let arguments: Vec<_> = smaller(size - 1 - left, depth).collect();
        for f in smaller(left, depth) {
            all.extend(
                arguments
                    .iter()
                    .map(|x| Proof::Apply(Rc::clone(&f), Rc::clone(x))),
            );
        }
    }
    all
}
```

Most of what comes out is nonsense: assumptions applied to themselves, functions called with the
wrong argument. It does not matter. We give each guess to the kernel, and take the first one that it
accepts with the right conclusion:

```rust
fn try_to_prove(goal: &Prop, largest: usize) {
    let parts = goal.parts();
    let mut tried = 0;
    let found = (1..=largest)
        .flat_map(|size| guesses(size, 0, &parts))
        .find(|guess| {
            tried += 1;
            check(&mut Vec::new(), guess).as_ref() == Some(goal)
        });
    match found {
        Some(proof) => println!("{goal}\n    guess {tried}: {proof}"),
        None => println!("{goal}\n    none of {tried} guesses is a proof"),
    }
}
```

```text
A → B → A
    guess 18: λ h0. λ h1. h0
A → (A → B) → B
    guess 3002: λ h0. λ h1. (h1 h0)
A → (A → B) → C
    none of 52692 guesses is a proof
((A → B) → A) → A
    none of 23170 guesses is a proof
```

After three thousand attempts the search has found the proof that you would have written. For the
third goal, which does not hold in general, it finds nothing. For the fourth it finds nothing
either. That one is Peirce's law. It is true in classical logic, and it has no proof from these
three rules (TPO, Chapter 5).

What have we learned about `guesses`? Nothing, and we need not. You could replace it by a clever
procedure, by a random one, or by a language model. The accepted proofs would be as good as
before. **Trust in the author has been replaced by trust in `check`.** This one fact is why it
makes sense to let machines write proofs.

Note also what the kernel does *not* do. It has no idea whether `A → (A → B) → B` was the
statement that you had in mind.

> [!NOTE]
> There is a second design, from Robin Milner's LCF. A theorem is a value of an abstract type, and
> the only functions that make such values are the rules of the logic. In Rust that would be
> `pub struct Theorem(Prop)` with a private field. No proof is kept, so none can be checked again
> by another program. Isabelle and HOL work like this. Lean, AnTT and Rocq keep the term.

### In the real systems

In Lean and AnTT the terms are richer, since there are dependent types, data types, recursion and
universes, and so the kernels are larger than thirty lines. The division of labor is the same.
When you write `by omega`, a program looks for a proof and writes a term. When you leave out an
implicit argument, the elaborator fills it in. The kernel sees only the finished term.

This limits what a bug can do. If the elaborator or a tactic has one, you may be refused something
that is right, or your text may be read as a *different statement* from the one you meant. But whatever
statement arrives at the kernel, the bug cannot get a wrong proof of it accepted. So two things
remain to be trusted: the kernel, and your reading of the statement. This chapter is about the
first, and Chapter 19 about the second.

## A sort for propositions

Now to the logic that the two kernels follow. The first difference is one that you have met since
Chapter 3. In Lean every statement has the type `Prop`, and data has the type `Type`. AnTT has
only `Type`. What does the extra sort buy?

### Lean: proofs are all alike

In Lean, two proofs of the same proposition are equal, and the kernel knows it without being told:

```lean
example (P : Prop) (h k : P) : h = k := rfl
```

This is **proof irrelevance**. It is what you want when a proof is attached to a value. A price
that must not be zero is a number with a proof. Two such prices are equal if the numbers are,
whatever the proofs look like:

```lean
def Priced := { cents : Nat // 0 < cents }

theorem same_price (a b : Priced) (same : a.val = b.val) : a = b := Subtype.ext same
```

It also has a price. If all proofs of `A ∨ B` are the same, then no program may find out by
looking at one which side it proves. Lean refuses this function:

```lean
/--
error: Tactic `cases` failed with a nested error:
Tactic `induction` failed: recursor `Or.casesOn` can only eliminate into `Prop`
-/
#guard_msgs (substring := true) in
def which (A B : Prop) (h : A ∨ B) : Nat :=
  match h with
  | .inl _ => 0
  | .inr _ => 1
```

The refusal is not a formality. Suppose it were allowed. A proof of `True ∨ True` by the left side
and one by the right side are equal by the first rule. But `which` would answer 0 for one and 1
for the other, so 0 would equal 1. The two rules belong together: *proofs are all alike*, and *no
data may come out of a proof*. If the kernel enforces the first and forgets the second in some
corner, it is broken.

That has happened. One of the bugs that Lean's developers repaired in August 2026 was exactly
this. The kernel has to ask "is this value a proof?" before it lets a program take a field out of
it. For a type in an unusual form the question was answered with no, when it should have been "I
cannot tell". A field with data could be read out of a proof, and from there to `False` it is the
short way that you have just seen.

(There are harmless exceptions. A program may take a proof of `A ∧ B` or of `a = b` apart, because
there is only one way in which such a proof can have been made, and so looking at it tells
nothing.)

### AnTT: being a proposition is something you prove

In AnTT a proposition is an ordinary type that happens to have at most one value. `IsProp A` says
so, and it is a statement like any other:

```antt
one_proof : (cents : ℕ) → IsProp (0 < cents)
one_proof cents = hlevel le_prop

one_reason : (m n : ℕ) → IsProp (m ≡ n)
one_reason m n = hlevel
```

`hlevel` is the tactic that finds such proofs by looking at how a type is built. It needs to be
told about `<`, and knows by itself that an equation between numbers is a proposition. With this
fact, prices behave as in Lean:

```antt
abbrev Priced : Type 0
Priced = (cents : ℕ) × (0 < cents)

same_price : (a b : Priced) → a.0 ≡ b.0 → a ≡ b
same_price a b same = Σ_prop_path one_proof same
```

The difference is who does the work. In Lean `same_price` needs no word about the proofs. In AnTT
we have to show that `0 < cents` has only one, and hand that over. This happens now and then in
practice, and is the cost of the design.

What do you get for it? There is one world instead of two. A type may turn out to be a
proposition, by a theorem, although nobody declared it as one. And nothing is forbidden that is
not dangerous. If you prove a statement with `⊎`, you may look at the proof and see which side it
was, as Chapter 3 did. If you want to hide the side, you say so with a truncation, `∥ … ∥₁`, and
*then* AnTT refuses to let you look. In Lean the sort of a statement decides this once and for
all.

### Statements about all statements

There is a second thing that `Prop` can do. Here is "or", defined without any data type: $A$ or
$B$ holds if everything that follows from each of them holds.

```lean
def Either (A B : Prop) : Prop :=
  ∀ C : Prop, (A → C) → (B → C) → C
```

Look at the type. The definition speaks about *all* propositions, and it is itself a proposition,
so it is one of those that it speaks about. A definition with this kind of circle is called
**impredicative**. Lean allows it for propositions, and only for them (TPO, Chapter 12).

AnTT does not allow it anywhere. Something that speaks about all types in `Type 0` lives one floor
higher:

```antt
Either : Type 0 → Type 0 → Type 1
Either A B = (C : Type 0) → (A → C) → (B → C) → C
```

and if you claim otherwise, you are told:

```text
ch14_universe.antt:5:14: TypeMismatch: expected type `Type 0`, but this has type `Type 1` (in `Either`)
```

In daily work you notice this as a number that you sometimes have to write after `Type`. The gain
is in the theory. Predicative systems are easier to justify, since what a type means depends only
on types that were there before.

| | Lean's `Prop` | AnTT |
|---|---|---|
| two proofs of one statement | equal, the kernel knows it | equal if you show `IsProp` |
| equality of values with a proof inside | no work | hand over the `IsProp` |
| looking at which side of an "or" was proved | forbidden | allowed for `⊎`, forbidden for `∨₁` |
| a statement about all statements | is a statement | is one level higher |
| a rule that the kernel must enforce for it | no data out of proofs | none of this kind |

## Making two things equal

A bill was split between two guests, one pays 12 and the other 9. Does it matter who pays which?
If not, "12 and 9" and "9 and 12" should be the *same* split. As pairs they are different. We want
a type in which they are equal, and mathematicians call that a **quotient**: take the pairs, and
glue together those that count as the same.

In Rust you would write an `impl PartialEq` that compares both ways round. That gives you an
operator `==`, and nothing else follows from it. Any function can still see the order, and will
sooner or later depend on it. A quotient is stronger. Equal means indistinguishable (Chapter 6),
so *no* function on the type can see the order, and somebody has to check this for each function.

### Lean: a construction with an axiom

Lean has a built-in type former for this. `Quot r` consists of the values of a type, taken up to
the relation `r`:

```lean
def Swapped (p q : Nat × Nat) : Prop := q = (p.2, p.1)

def Split : Type := Quot Swapped

def shares (a b : Nat) : Split := Quot.mk _ (a, b)

theorem swap (a b : Nat) : shares a b = shares b a := Quot.sound rfl

theorem same_sum (p q : Nat × Nat) (h : Swapped p q) : p.1 + p.2 = q.1 + q.2 := by
  subst h; exact Nat.add_comm ..

def total : Split → Nat := Quot.lift (fun p => p.1 + p.2) same_sum

example (a b : Nat) : total (shares a b) = a + b := rfl
```

`Quot.mk` puts a pair into the quotient. `Quot.sound` says that related pairs have become equal,
and it is an **axiom**. Equality in Lean is a data type whose only constructor is `rfl`
(Chapter 6), so an equation between things that are not already the same cannot be built. It has
to be assumed. `Quot.lift` defines a function on the quotient, and wants two arguments: the
function on pairs, and the proof `same_sum` that it does not care about the order.

### AnTT: a constructor for an equation

In AnTT an equation is a path, a thing that can be built. So why not let a data type have
constructors for paths too?

```antt
pub data Split : Type 0 where
  shares : ℕ → ℕ → Split
  swap : (a b : ℕ) → shares a b ≡ shares b a

same_sum : (a b : ℕ) → a + b ≡ b + a
same_sum a b = omega

total : Split → ℕ
total (shares a b) = a + b
total (swap a b i) = same_sum a b i
```

`Split` has two constructors. `shares` makes a split from two numbers, and `swap` makes an
equation between two splits. A type like this is called a **higher inductive type**. A function on
it needs a clause for each constructor. The clause for `swap` gets a point `i` on the path, and
has to say where the result is at that point. At the two ends it must agree with the first clause.
So it is a path from `a + b` to `b + a`, and that is what `same_sum` is.

The obligation is the same as in Lean, and here it has the form of a missing case. This is what
happens if you try to cheat:

```antt
first : Split → ℕ
first (shares a b) = a
first (swap a b i) = a
```

```text
ch14_first.antt:9:22: BoundaryMismatch: in `first`: make the case `first (swap a b i)` compute to the wanted value on the face `i = 1`, or change the end point's clause; match a later argument alike in the two clauses
  on the face `i = 1` the case `first (swap a b i)` gives `a`, where `b` is wanted (at type `ℕ`): a clause for the path constructor `swap` must agree there with the clauses for its end points
```

"The first share" is not a function on splits, since a split has no first share. AnTT finds the
end of the path at which the answer would have to be `b`.

> [!NOTE]
> `Split` as it stands is good enough for `total`, and not yet the real quotient. It says that
> `shares a b` and `shares b a` are equal, and it does not say that they are equal in only one
> way. The library's `Quot` adds a constructor for this. Lean does not have this worry, because
> there any two proofs of an equation are the same.

A relation that glues things together occurs in many specifications: a set given by a list in any
order, a map given by its entries, an amount in cents or in euros. The usual way out, in both
systems, is to avoid the quotient. Contracts compare *models* instead of values, and a good model
has no superfluous detail. That is the subject of Chapter 7.

## When two types are equal

There is one more thing that can be equal: types themselves. Here the two theories do not just
differ. They exclude each other.

When would you call two types the same? A Rust programmer has met the question. `[u8; 4]` and
`u32` have the same number of values, and `from_be_bytes` and `to_be_bytes` lead from one to the
other and back without loss. We still do not call them the same type, and we call the functions
where they are needed. What if the language did that for us?

**Univalence** is the principle that an invertible conversion between two types *is* an equation
between them. AnTT has it, as a construction called `ua`. Take the simplest conversion that is not
trivial. The function `not` maps `Bool` to `Bool`, and it is its own inverse. So it gives us an
equation between `Bool` and `Bool`, different from `refl`:

```antt
flipped : Bool ≡ Bool
flipped = ua not_equiv

moved : transport flipped true ≡ false
unfolding flipped transport
moved = refl

not_refl : ¬ (flipped ≡ refl)
not_refl h =
  true≢false (sym (transport_refl true) ∙ ap (λ p. transport p true) (sym h) ∙ moved)
```

`transport` carries a value along an equation between types, and here is where the conversion
comes back: carrying `true` along `flipped` applies `not`. The computation is done by the checker,
as `refl` shows. No axiom is involved. The equation remembers how the two types correspond. This
is the third theorem: `flipped` is not `refl`. There are two different proofs of `Bool ≡ Bool`.

Now you see why Lean cannot have this. There, all proofs of a statement are alike, and
`Bool = Bool` is a statement:

```lean
theorem unmoved (e : Bool = Bool) (b : Bool) : cast e b = b := rfl

theorem no_flip (e : Bool = Bool) (moved : cast e true = false) : False := by
  cases moved
```

Every proof of `Bool = Bool` moves every value to itself. If somebody added univalence as an
axiom, `no_flip` would turn it into a proof of `False`. Proof irrelevance for equations and
univalence are both reasonable ideas, and a theory has to choose.

### What it means for programs

Not much, and that should be said clearly. Univalence is a gift to people who formalize
mathematics, where "the same up to renaming" is an everyday notion. A contract about a till does
not need it, and this book does not use it again. Of the 20,744 AnTT files in Rattle's own folder,
two import it. Nothing false about numbers follows from it either. `one_reason` above said that
two numbers can be equal in only one way.

One of the two files is instructive, though. It holds a warning, and here is ours after its model.
Think of a value that carries its own type with it, a little like a `Box<dyn Any>`:

```antt
value_lost : ◌≡◌ {A = (A : Type 0) × A} (Bool, true) (Bool, false)
unfolding flipped
value_lost = λ i. (flipped i, ua-glue_path not_equiv {a = true} {b = false} refl i)
```

The pair of the type `Bool` and the value `true` is equal to the pair of the type `Bool` and the
value `false`. No lie has been told. The equation walks along `flipped`, and what `true` is called
at one end is called `false` at the other. But it follows that no function on such pairs can give
you the value back, not even if you know that the type is `Bool`. Whoever specifies something like
`Any` in AnTT has to store a *name* for the type instead. In Lean the pairs are different, as you
would expect:

```lean
theorem value_kept : (⟨Bool, true⟩ : (A : Type) × A) ≠ ⟨Bool, false⟩ := by
  intro h; cases h
```

So the choice of a theory reaches down to a question that a library author might ask on an
ordinary day.

## Axioms, counted

An **axiom** is a statement that the kernel accepts without a proof. A kernel can be perfect and
its verdict worthless, if a false axiom was let in before. So it is worth asking which axioms a
proof rests on, and in Lean the command for it is `#print axioms`. Here it is, on four small
theorems:

```lean
theorem by_computing : 2 ^ 10 = 1024 := rfl
theorem by_omega (a b : Nat) (h : a < b) : ¬ b ≤ a := by omega
theorem by_grind (a b : Nat) (h : a < b) : ¬ b ≤ a := by grind
theorem by_running : (List.range 2000).length = 2000 := by native_decide

/-- info: 'Ch14.by_computing' does not depend on any axioms -/
#guard_msgs in #print axioms by_computing

/-- info: 'Ch14.by_omega' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms by_omega

/-- info: 'Ch14.by_grind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms by_grind

/-- info: 'Ch14.by_running' depends on axioms: [by_running._native.native_decide.ax_1_1] -/
#guard_msgs in #print axioms by_running
```

Lean's standard foundation has three axioms, and you will see them again and again:

- `propext`: propositions that imply each other are equal.
- `Quot.sound`: related things are equal in the quotient. Function extensionality follows from it
  (Chapter 6).
- `Classical.choice`: from the mere fact that a type has a value, you get one. Excluded middle
  follows.

Nobody doubts them, and Mathlib uses all three without comment. Note that the list tells you about
the *proof*, not the statement. "If `a < b`, then not `b ≤ a`" needs no axiom, and Exercise 5 asks
you for a proof without one. `omega` and `grind` rest on library lemmas that were proved with
them.

The last line is of another kind. `native_decide` compiles the question, runs the program, and
believes the result. What it adds is an axiom with a long name that says "this computation
returned true". The compiler and everything that the program calls now belong to what you trust.
For a proof about the length of a list that is a bad bargain, and for a computation with a billion
steps there may be no other way. It is good that the list shows it.

AnTT rests on no axiom by default. Functions and quotients do not need one, as we saw. Excluded
middle and choice exist under the names `Prim.Axiom.lem` and `Prim.Axiom.ac`, and a project must
list in its `antt-project.json` which of them it accepts. Otherwise a proof that uses one is
refused.

### A false axiom

This is how easy it is to lose everything:

```lean
axiom free_lunch (price : Nat) : price = 0

theorem all_the_same (a b : Nat) : a = b := (free_lunch a).trans (free_lunch b).symm

/-- info: 'Ch14.all_the_same' depends on axioms: [free_lunch] -/
#guard_msgs in #print axioms all_the_same
```

Whoever wrote `free_lunch` was perhaps thinking of one particular lunch. All numbers are equal
now, and Lean says nothing about it unless you ask. The same in AnTT:

```antt
axiom free_lunch : (price : ℕ) → price ≡ 0

all_the_same : (a b : ℕ) → a ≡ b
all_the_same a b = free_lunch a ∙ sym (free_lunch b)
```

```text
ch14_axiom.antt: what was checked declares or rests on 1 axiom, which nothing proves:
ch14_axiom.antt: axiom: messages.ch14_axiom.free_lunch
ch14_axiom.antt:7:7: AxiomNotAccepted: this check does not accept the axiom `messages.ch14_axiom.free_lunch`, on which `all_the_same` rests. To accept it, add "messages.ch14_axiom.free_lunch" to the list "axioms" at the top of antt-project.json, or pass `--allow-axioms messages.ch14_axiom.free_lunch` to `antt check`
```

AnTT asks before it accepts. That is a better default, and it is not a guarantee, because its
permission is for a *name*. If the statement behind the name changes, nobody asks again, and
AnTT's documentation says so.

In a verified program, axioms do not come from logic. They come from the edges. Rattle turns the
contract of each foreign function, one written in C for example, into an axiom, since it cannot
look inside. "The function returns a number below 100" is then taken for granted, and if the C
code returns 100 once, every theorem above it is about a world that does not exist. This is why
Rattle prints its axioms with each verdict, and why the list deserves to be read.

## How much is trusted

Now we can put numbers side by side. They are from AnTT's own overview, counted on 16 December
2026, and we have not counted them again.

| | Lean | AnTT |
|---|---|---|
| since | 2013 | 2026 |
| all of the program | 219,000 lines | 501,743 lines |
| the kernel | 5,850 lines; 20,000 with its runtime | 17,238 lines, and 8,233 that hand it the terms |
| axioms that nearly everybody uses | three | none |
| numbers | trusted code for large ones | trusted code, if a project switches it on |
| known ways to a false statement | eight repairs in the releases of August and September 2026 | 31 cases since the end of August, most of them through the cache; eight still open |

The table invites the wrong conclusion in two directions. Lean's kernel is smaller. But size is
only a rough measure of how much can go wrong. And AnTT's long list of faults is partly a sign of
diligence, as its authors searched for them hard and published what they found. The facts that
weigh most are not in the table.

**Age and eyes.** Lean's kernel has been read, attacked and written anew by other people for more
than ten years. AnTT's says of itself: "The main kernel has days of attack behind it, not months,
and may have holes." It adds that no person has read it line by line, and that no outside person
has audited it. Take these sentences at their word.

**What the bugs were like.** They are not exotic. In both systems one was a counter that
overflows. One of Lean's was a result that was stored and used again where it did not hold, and
another a check that was left out because a value looked harmless. Most were found by people or
programs that searched for them on purpose. Lean's eight need a crafted input that no ordinary
source file contains. Of the four in AnTT's present kernel, three could be written in ordinary
source. All eight and all four are repaired. Such bugs matter most to you if you accept proofs
from strangers.

**A second opinion.** A term can be checked again by a different program. For Lean this has become
a sport. The *Lean Kernel Arena* gives several hundred good and bad proofs to every checker that
somebody submits. On 26 December 2026 it listed 34 besides the official one. Of these 29 get
through all of Mathlib, and nine come with a formal proof of their own consistency, according to
their authors. AnTT has two kernels by the same authors. The second one was translated to Lean and
proved to accept no proof of falsity, for its own version of the rules. The proof is not
published, and the authors remark that where it is silent this kernel "is no independent judge",
since it was written from the first one's code.

Lean wins this comparison, and AnTT's authors say it themselves: the outside checkers are "the
strongest here". It is an advantage that no amount of code can replace. It takes a community, a
stable format for terms, and years.

### Asking for a second opinion

Both second checks take one line. For Lean, `leanchecker` comes with the toolchain and gives the
finished files to the kernel once more, without the elaborator and the tactics:

```sh
cd code/lean && lake build && lake env leanchecker Book.Ch14.Theory
```

For AnTT, fill an empty cache and hand it to the second kernel:

```sh
export ANTT_CACHE_DIR=$(mktemp -d)
cd code/antt && antt check . && antt-core --allow-native-ext nat "$ANTT_CACHE_DIR"
```

This book does both whenever its examples are tested. The second kernel goes through all of the
AnTT code of this book and the two libraries beneath it, more than 11,000 items, in a quarter of a
second on an M4 Pro. *Search is slow, checking is fast*: this is the asymmetry that everything
here lives from.

`leanchecker` runs the same kernel again, so it finds tricks in between and not faults of the
kernel itself. For those you need one of the other checkers, in a current version. The false proof
of the Collatz case passed an old version of the second checker, thanks to an unrelated bug that
had just been repaired. A second opinion is worth as much as it is up to date.

## Putting it together: a proof from a stranger

Somebody sends you a repository with a theorem that you would like to use. The author may be a
colleague, a student or a program. What do you do before you believe it?

1. **Read the statement.** Not the proof. Follow every definition in it down to things that you
   know. This is the only step that no tool can do for you, and Chapter 19 is about how it goes
   wrong.
2. **Ask for the axioms.** With Lean, `#print axioms`, and expect at most the three. With AnTT,
   read what the check prints, and look at the list in the project file. With Rattle, read the
   verdict. A name that you do not know is a question to the author.
3. **Check from the source.** Not from files that came along, and in AnTT with `--no-cache` or an
   empty cache, because by default it believes what its cache says.
4. **Ask a second kernel,** and see that both are current.
5. **Consider the source.** Does the result contradict what experts expect? A proof that a famous
   conjecture is false deserves the fourth step. A lemma about lists does not.

Think it through for the Collatz file. The first step finds nothing wrong, and there is no
`sorry`. The third accepts it. The fourth step, with a current version, says no. And the fifth
would have sent you there. The system as a whole worked: a strange result, a search of three days,
a repair within an hour, and new tests for all other checkers. No theorem that anybody relied on
had to be withdrawn, as far as we know.

This is a more modest claim than "a proof is certain", and it is still a strong one. Compare it
with what you do for a program without a proof. There, the trusted part is all of it.

## Common confusions

**"The kernel proves theorems."** It proves nothing. It reads a finished term and says yes or no.
Finding the term is the work of others.

**"No axioms, so nothing is taken on trust."** The rules of the logic, the kernel's code, the
compiler and the processor remain. An axiom is only the part of the trust that has a name.

**"AnTT has no proof irrelevance."** For each proposition it is a theorem that you can prove or
let `hlevel` prove. What is missing is the rule that makes it automatic. (For falsity and
negations AnTT has even that.)

**"With univalence, `true` and `false` could be confused."** Only if you carry a value along
`flipped`, and then the conversion is applied. `true ≡ false` is refutable in AnTT, and we have
just used that.

**"Classical axioms are dangerous."** Excluded middle and choice have been studied for a century,
and Lean's theory is known to have room for them. (For AnTT the same is expected and not proved,
as its authors note.) The dangerous axiom is the one that somebody added on Friday to get rid of a
goal.

**"A bug in the kernel makes all proofs worthless."** A bug opens one particular path. After the
repair, everything is checked again, and what does not use that path is accepted as before.

## Summary

- A proof assistant is a large program that writes proofs and a small one that checks them. Only
  the small one, the kernel, has to be right.
- It does not matter who writes a proof. This is what makes it reasonable to let language models
  do it.
- In Lean, propositions have a sort of their own. Their proofs are all alike, and so no data may
  come out of them.
- In AnTT, a proposition is a type for which you can prove that it has at most one value. This
  costs a little work, and nothing harmless is forbidden.
- A quotient makes different things equal, and every function on it must respect that. Lean
  assumes the equation by an axiom, and AnTT builds it with a constructor.
- In AnTT an invertible conversion between types is an equation between them. Lean's rule that
  proofs are alike excludes this.
- Ask every proof for its axioms. The false ones hide at the edges, where a program meets code
  that was not verified.
- Kernels have had bugs. Age, readers and independent second checkers say more about a kernel than
  its number of lines, and in this respect Lean is far ahead.

## Exercises

1. Break the kernel. In `check`, replace the test `check(known, x)? == *a` by one that only asks
   whether `x` proves *something*. What does the search now find for the third goal? Explain the
   term. How would you write the same trick with `transmute`?
   *Hint:* look at the type of the function that is applied, and remember that `Assume` may assume
   any proposition.
2. Prove in AnTT that `(0 < n) × (n < 100)` is a proposition for every `n`. What would you have to
   do in Lean?
   *Hint:* `hlevel` with the same lemma as before.
3. Define `gap : Split → ℕ`, the difference between the two shares, in both systems. What forces
   you to treat both orders alike?
   *Hint:* `(a - b) + (b - a)`, where `5 - 7` is 0.
4. Show that no function on `Split` returns the first share: from `f : Split → ℕ` and
   `(a b : ℕ) → f (shares a b) ≡ a` derive `⊥`.
   *Hint:* `shares 0 1` and `shares 1 0`. The equation between them, seen through `f`, is
   `ap f (swap 0 1)`.
5. Prove "if `a < b`, then not `b ≤ a`" in Lean so that `#print axioms` lists nothing.
   *Hint:* the core library has a lemma whose name says just that: `Nat.not_le_of_gt`. Can you do
   it from `Nat.lt_irrefl` as well?
6. Your team's Rattle program calls a C library for the exchange rate, with the contract "the rate
   is greater than zero". Which statements about your program now depend on the library? How would
   you notice that a new version of it returns 0 on a holiday?
   *Hint:* there is an axiom with a name. For the second question, no proof can help. What can?
