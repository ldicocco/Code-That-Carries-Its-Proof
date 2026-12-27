<!-- verified: rattle 3237c14 -->
# Chapter 6 · Equality and Computation

Two questions sound alike. Is `2 + 3` equal to `5`? Is `n + m` equal to `m + n`? A child
answers yes to both. A proof checker answers them in two different ways, and most of the
time that you will ever lose with a proof assistant is lost between the two.

The first is settled by running the program on both sides and comparing the results. Nobody
has to argue. The second cannot be settled like that, because `n` and `m` are not numbers yet,
and nothing runs. It needs a proof, and once there is one, somebody has to say where it is to
be used. In the last chapter a vector of length `n + m` was refused where one of length
`m + n` was expected. The checker was not being stupid. It had been asked a question of the
second kind in a place where it only answers questions of the first.

This chapter sorts the two apart. It is the most theoretical chapter of Part II, and it pays
for itself quickly: once you know which question you are asking, you know which tool answers
it. Then it asks a question that sounds like philosophy and is not. If `a ≡ b` is a type, what
are its values? Lean and AnTT give different answers, and the difference explains things that
you will meet in every specification.

**In this chapter you will learn:**

- which equations a checker sees by itself, and how to predict it
- why a type checker has to run programs, and what follows from that
- what `subst`, `▸` and `rw` have in common
- what an equation is made of in Lean and in AnTT
- why two functions that agree everywhere are equal, and what that costs in each system
- when a definition should be open to the checker, and when shut

## Two kinds of yes

Here are nine equations, all of them true, and what Lean says when the proof is `rfl`, "look
for yourself":

```lean
example : 2 + 3 = 5 := rfl
example (n : Nat) : n + 0 = n := rfl
example (n m : Nat) : n + (m + 1) = (n + m) + 1 := rfl
example (n : Nat) : 0 + n = n := by fail_if_success rfl
                                    exact Nat.zero_add n
example (n m : Nat) : n + m = m + n := by fail_if_success rfl
                                          exact Nat.add_comm n m
example (xs : List Nat) : [] ++ xs = xs := rfl
example (xs : List Nat) : xs ++ [] = xs := by fail_if_success rfl
                                              exact List.append_nil xs
example (f : Nat → Nat) : (fun x => f x) = f := rfl
example (p : Nat × Nat) : (p.1, p.2) = p := rfl
```

(`fail_if_success` runs a tactic and is content only if it fails. So this file is checked in both
directions: `rfl` works in six cases, and it does not in the other three.)

The same nine in AnTT, with the unary numbers of the standard library, get the same answers.
With the native numbers that contracts use, the answers about numbers change:

| | Lean | AnTT, unary | AnTT, native |
|---|---|---|---|
| `2 + 3` is `5` | sees it | sees it | sees it |
| `n + 0` is `n` | sees it | sees it | wants a proof |
| `n + suc m` is `suc (n + m)` | sees it | sees it | wants a proof |
| `0 + n` is `n` | wants a proof | wants a proof | wants a proof |
| `n + m` is `m + n` | wants a proof | wants a proof | wants a proof |
| `[] ++ xs` is `xs` | sees it | sees it | sees it |
| `xs ++ []` is `xs` | wants a proof | wants a proof | wants a proof |
| `λ x. f x` is `f` | sees it | sees it | sees it |
| `(p.0, p.1)` is `p` | sees it | sees it | sees it |

What the checker sees is called **definitional equality**. It computes both sides as far as they
go, and compares. What needs a proof is **propositional equality**: a statement `a ≡ b`, which is a
type, and which has a value or has none. The first kind implies the second, by `refl`. The
converse is the mistake that this section is about.

To predict which it will be, ask one question: *what is the computation waiting for?* Addition is
defined by looking at its second argument:

```text
n + zero   =  n
n + suc m  =  suc (n + m)
```

So `n + 0` can take a step, and `0 + n` cannot, since `n` might be zero or might not. For the same
reason `[] ++ xs` computes and `xs ++ []` does not, because `++` looks at its *first* argument. AnTT
says so in the last line of each refusal:

```text
ch06_unary.antt:9:14: TypeMismatch: in `zero_add`: expected type `0 + n ≡ n`, but this has type `0 + n ≡ 0 + n`
  computed as far as they go, the two types are `Path ℕ (0 + n) n` (expected) and `Path ℕ (0 + n) (0 + n)` (found)
  `0 + n` computes no further: `◌+◌` matches on `n`
ch06_unary.antt:12:17: TypeMismatch: in `append_nil`: expected type `xs ++ [] ≡ xs`, but this has type `xs ++ [] ≡ xs ++ []`
  computed as far as they go, the two types are `Path (List ℕ) (xs ++ []) xs` (expected) and `Path (List ℕ) (xs ++ []) (xs ++ [])` (found)
  `xs ++ []` computes no further: `◌++◌` matches on `xs`
```

"`0 + n` computes no further: `◌+◌` matches on `n`." This is the sentence to look for. A computation
that waits for a variable is **stuck**, and a stuck computation is equal only to itself. When you
meet one in a goal you have two choices. You can supply what it waits for, by a case distinction or
an induction on that variable, or you can use a lemma that was proved in this way before.

The native numbers of the last column are not waiting for a constructor. Their addition is done by
the machine, on finished numbers only. `omega` closes the gap, and you do not notice the difference
in practice.

> [!TIP]
> The names of library lemmas often tell you which side is stuck. Lean has a theorem `Nat.zero_add`
> that you will use every day, and a `Nat.add_zero` whose proof is `rfl`.

### Checking types means running programs

This is less innocent than it looks. To accept `head v` for `v : Vect A (2 + 3)`, the checker has to
find out that `2 + 3` is a successor. So it has to compute, and what it computes was written by you.
Three consequences follow.

**Programs in types must end.** If a definition ran forever, so would the checker. Chapter 3 gave a
reason of logic for the termination check, and here is one of engineering.

**The checker can be slow, and it is not to blame.** If you put a prime test into a type, it will
search for divisors.

**How a function is written becomes visible.** Two definitions of the same function may be equal for
every input, and still differ in what the checker sees. That is why `m + n` in the type of `append`
worked and `n + m` did not. We come back to this at the end of the chapter, since choosing a
definition is one of the decisions that you make when you write a specification.

## Moving evidence along an equation

You have a proof that two things are equal. What may you do with it? One thing, and all others are
cases of it: *whatever is true of one is true of the other*.

```antt
move : {A : Type 0} (P : A → Type 0) {a b : A} → a ≡ b → P a → P b
move P same h = subst P same h

reorder : (food drinks : ℕ) → Shares (food + drinks) → Shares (drinks + food)
reorder food drinks shares = subst (λ total. Shares total) omega shares
```

`P` is a family, any family. From evidence that `P` holds of `a`, and an equation between `a` and `b`,
we get evidence that `P` holds of `b`. This is called **transport**, and `subst` is AnTT's name for
it.

The second function uses it. In Chapter 5, `Shares total` was the type of the lists that add up to
`total`. Somebody has split the sum of food and drinks, and we need a split of the sum of drinks and
food. The family is `λ total. Shares total`, the equation is `food + drinks ≡ drinks + food`, and
`omega` proves it on the spot. The list itself does not change. Only what we know about it is
restated.

Lean has the same function and writes it `▸`. Its tactic `rw` is the form in which you will use it
most:

```lean
theorem move {α : Type} (P : α → Prop) {a b : α} (same : a = b) (h : P a) : P b :=
  same ▸ h

example (total paid : Nat) (same : total = paid) (h : 0 < total) : 0 < paid := by
  rw [← same]; exact h
```

`rw [e]` looks for the left side of `e` in the goal, takes everything around it as the family `P`, and
moves. So "rewriting" is transport with the family found by a search. This also explains its most
frequent failure. If the left side does not occur in the goal, because it stands there in a form that
is equal by definition and written differently, there is no family to be found, and `rw` gives up on
something that looks obvious to you.

### Equal means indistinguishable

Leibniz proposed to turn this around: two things *are* equal if whatever is true of one is true of the
other. Both systems can prove that this comes to the same:

```antt
leibniz : {A : Type 0} {a b : A} → ((P : A → Type 0) → P a → P b) → a ≡ b
leibniz {a = a} alike = alike (λ x. a ≡ x) refl
```

If every property of `a` is a property of `b`, take the property "is equal to `a`". It holds of `a`, so
it holds of `b`. The proof is a program that picks one particular `P`.

Keep the sentence for later. In a contract, "equal" means that nothing which contracts can say tells
two values apart. Chapter 7 shows two buffers that are equal in this sense and differ in memory, since
contracts cannot see their capacity.

## What an equation is made of

If `a ≡ b` is a type, somebody has to say what its values are.

### Lean: one constructor

In Lean equality is an inductive type like any other. This is a copy of it:

```lean
inductive Same {α : Type} (a : α) : α → Prop where
  | refl : Same a a

theorem Same.symm {α : Type} {a b : α} : Same a b → Same b a
  | .refl => .refl
```

It is a family with an index, as `Vect` was, and it has a single constructor. `Same a b` has a value
only if `b` *is* `a`. The proof of symmetry shows how one works with it. Match on the evidence. There
is only one case, and in this case `b` has become `a`, so what is left to show is `Same a a`.

The definition is short and strange. It says nothing about what equality of functions should be, or
of anything else. It gives every type the smallest relation that is reflexive, and leaves the rest to
axioms.

### AnTT: a path

AnTT starts from a picture. Take a line with two ends, 0 and 1. An equation between `a` and `b` is a
function on this line whose value is `a` at one end and `b` at the other. It is called a **path**. This
is less mysterious in code than in words:

```antt
stand_still : {A : Type 0} (a : A) → a ≡ a
stand_still a = λ i. a

along : {A B : Type 0} (f : A → B) {a b : A} → a ≡ b → f a ≡ f b
along f p = λ i. f (p i)

agree : {A B : Type 0} {f g : A → B} → ((x : A) → f x ≡ g x) → f ≡ g
agree h = λ i x. h x i
```

In each definition `i` is a point on the line.

- `stand_still` is `refl`. The path from `a` to `a` that never moves.
- `along` says that a function takes equal arguments to equal results. Lean's `congrArg` proves it by
  matching. Here you walk along `p` and apply `f` to the point where you are. At the end 0 that is
  `f (p 0)`, which is `f a`, and at the end 1 it is `f b`.

![A path from a to b, and what f makes of it.](../images/ch06-path.svg)

- `agree` is the interesting one, and the next section is about it.

You may not look at `i` and ask whether it is 0. That would allow you to jump from `a` to any other
value halfway, and everything would be equal to everything. A path has to treat all points alike.
This is what makes "function on a line" a sensible idea of equality.

That is all you need in order to read the library. You will seldom write a `λ i.` yourself. In this
book the two systems' equations behave alike nearly everywhere, and `ap`, `sym`, `∙` and `subst` are
the vocabulary that you use for them (Appendix C). The cubical theory behind the picture has much more
to it, such as paths between paths. Chapter 14 says what it is good for.

## Functions that agree everywhere

`λ n. n + n` and `λ n. 2 * n` are two programs. They give the same result for every number. Are they
equal?

You would like to say yes. If a specification contains functions, and many do, "the prices after the
change" or "the state of every table", then you want to replace one by the other. The definition of
equality in Lean cannot give you that by itself. The two are different terms, both are stuck without
an argument, and there is only the constructor `refl`. Yet no program could tell them apart.

In AnTT, this is `agree` from the last section. We are given `h`, which takes every `x` to a path from
`f x` to `g x`. We want a path from `f` to `g`, a function of `i` that returns a function of `x`. So
take `i`, take `x`, and answer `h x i`. It is an exchange of two arguments. The library calls it
`fun_ext`:

```antt
abbrev double : ℕ → ℕ
double n = n + n

abbrev twice : ℕ → ℕ
twice n = 2 * n

one_function : double ≡ twice
one_function = fun_ext λ n. omega

one_list : (xs : List ℕ) → map double xs ≡ map twice xs
one_list xs = ap (λ f. map f xs) one_function
```

`one_list` uses the result. The two lists are equal because the two functions are, by walking along
the path between them with everything else held fixed. No induction on `xs` was needed.

In Lean it is a theorem too, and the tactic `funext` applies it:

```lean
theorem doubles : (fun n : Nat => n + n) = (fun n => 2 * n) := by
  funext n; omega

/-- info: 'funext' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms funext
```

The message in the listing tells you the difference. Lean derives the theorem from the axiom
`Quot.sound`, one of the three that nearly every development uses, and you may accept it without a bad
conscience. In AnTT there is no axiom, because its idea of equality had functions in mind from the
start.

Rattle's specifications profit from this in an unspectacular way. A map from keys to values can be
described as a function, "after the call it is the old function, except at `key`", and two such
descriptions that agree on every key may replace each other. No verdict lists an axiom for it.

## When yes is too expensive

So far more computing looked better than less, since each equation that the checker sees by itself is
one that you need not prove. Chapter 4 told you that AnTT nevertheless shuts every definition, and gave
the reason: a proof that sees how a thing is computed depends on it. Now you can see what the choice does
to the goals. Here is one statement about Chapter 1's splitter, with a hole for its proof, twice:

```antt
closed : (total guests : ℕ) → 0 < guests → length (split total guests) ≡ guests
closed total guests some = ?

opened : (total guests : ℕ) → 0 < guests → length (split total guests) ≡ guests
unfolding split
opened total guests some = ?
```

```text
ch06_open.antt:10:28: goal ? in `closed`
    total : ℕ
    guests : ℕ
    some : 0 < guests
  ⊢ length (split total guests) ≡ guests  (`length (split total guests)` computes no further: `length` matches on `split total guests`)
ch06_open.antt:14:28: goal ? in `opened`
    total : ℕ
    guests : ℕ
    some : 0 < guests
    unfolding split
  ⊢ length (split total guests) ≡ guests  (unfolded: length (replicate (total % guests) (total / guests + 1) ++ replicate (guests - total % guests) (total / guests)) ≡ guests)  (`replicate (total % guests) (total / guests + 1) ++ replicate (guests - total % guests) (total / guests)` computes no further: `◌++◌` matches on `replicate (total % guests) (total / guests + 1)`)
    (to paste this, add: from Prim.Native.Nat use ◌%◌, ◌+◌, ◌-◌, ◌/◌; from native.List use replicate; from std.List use ◌++◌)
```

With `split` shut, the goal is about the splitter. It is short, and stuck in a way that tells you what is
missing: a lemma about the length of `split`. With `split` open the goal is about replicated lists,
quotients and remainders. It is three times as long, and it is the one that you want while you prove that
lemma. Afterward you never want to see it again.

This is the whole art. **Open a definition to prove its laws. Then shut it, and use the laws.** Someone who
reads a goal, be it a person or a language model with a limited context, sees the notion or its
implementation, never both.

### Lean has come to the same conclusion

For most of its life Lean left definitions open. Files that begin with the word `module`, a recent
addition, work differently. The body of a public definition stays inside:

```lean
public def withTip (cents : Nat) : Nat := cents + cents / 10

public theorem le_withTip (cents : Nat) : cents ≤ withTip cents := by
  simp only [withTip]; omega
```

Another module can use `withTip`, and the lemma about it, and that is all:

```lean
#guard_msgs (drop error) in
example : withTip 1000 = 1100 := rfl   -- refused: the body is not visible here

example : withoutTip 1000 = 1000 := rfl

example (bill : Nat) (some_bill : 0 < bill) : 0 < withTip bill :=
  Nat.lt_of_lt_of_le some_bill (le_withTip bill)
```

The first example is refused, although both sides are closed numbers and one would only have to compute.
The body is not there to be computed. `withoutTip` works, because its declaration was marked:

```lean
@[expose] public def withoutTip (cents : Nat) : Nat := cents
```

You know this design from Rust, down to the reasons for it. A `pub fn` has a public signature and a body
that callers must not rely on, and callers need not be checked again when only the body has changed.
`@[expose]` is a little like `#[inline]`, which also hands the body on to other crates. In Lean it
becomes part of the bargain as well.

### What this means for a specification

Rattle's guide writes the definitions of a crate's `specs/` as `abbrev pub`, and now you can say why. A
contract is a type, the prover has to compute with it in order to prove it, and a shut definition would
stop it. For a small definition such as `larger`, which only gives a name to a formula, that is right.

It is not right for everything. A specification may contain a notion with an interesting body, such as
"the shares of a fair split" or "the state after a list of sales". If it is open, every goal in the crate
that mentions it shows the body. Then shut it, mark it `unfoldable`, and publish its two or three laws as
lemmas. A good question to ask is the one that you ask about a function: would I inline this?

## Putting it together: two ways to add up a bill

`sum` from Chapter 4 adds the first line to the sum of the rest. A programmer would write a loop, with a
running total, and that is a second definition:

```antt
unfoldable pub tally : ℕ → List ℕ → ℕ
tally so_far [] = so_far
tally so_far (x ∷ rest) = tally (so_far + x) rest

tally_sum : (so_far : ℕ) (xs : List ℕ) → tally so_far xs ≡ so_far + sum xs
unfolding tally sum
tally_sum so_far [] = omega
tally_sum so_far (x ∷ rest) = omega (tally_sum (so_far + x) rest)
```

`tally so_far xs` returns `so_far` when the list is empty, and otherwise adds the first number to it and goes
on. `tally 0` and `sum` are the same function. The theorem `tally_sum` says so, in a slightly stronger form:
for *every* starting value. This is needed, because `so_far` changes on the way. In the second clause we call
`tally_sum` with `so_far + x`, and a theorem about 0 would not apply there. Whenever a proof about a loop gets
stuck, this is the first thing to try: say what is true in the middle, and not only at the start. Chapter 11
will call it an invariant.

Now suppose that you need three facts about the total of a bill: what it is for an empty list, what a further
line at the front does, and what happens when two bills are joined. Compare what they cost:

| | with `sum` | with `tally 0` |
|---|---|---|
| the empty bill costs 0 | `refl` | `refl` |
| a line at the front | `refl` | needs `tally_sum` |
| two bills joined | one induction (Chapter 4) | needs `tally_sum` |

```antt
sum_first : (x : ℕ) (xs : List ℕ) → sum (x ∷ xs) ≡ x + sum xs
unfolding sum
sum_first x xs = refl

tally_first : (x : ℕ) (xs : List ℕ) → tally 0 (x ∷ xs) ≡ x + tally 0 xs
tally_first x xs = omega (tally_sum 0 (x ∷ xs), tally_sum 0 xs, sum_first x xs)

tally_append : (xs ys : List ℕ) → tally 0 (xs ++ ys) ≡ tally 0 xs + tally 0 ys
tally_append xs ys =
  omega (tally_sum 0 (xs ++ ys), tally_sum 0 xs, tally_sum 0 ys, sum_append xs ys)
```

For `tally`, the second row is a small surprise. `tally 0 (x ∷ xs)` computes to `tally (0 + x) xs`, and there it
is stuck, since what happens next depends on `xs`. The running total has gone into the computation, and it
cannot be pulled out again without the theorem.

So the two are equal in the second sense and not in the first, and each is good for something. `sum` is the
better *specification*: its clauses are what a person would say about a total, and the facts come cheap. `tally`
is the better *program*, because it is a loop. The theorem between them lets you have both. This is the pattern
of all that follows. A contract speaks in terms that are easy to reason about, the code does what is fast, and
one proof connects them.

## Common confusions

**"`refl` proves that both sides are written alike."** It proves that they compute to the same. `2 + 3` and `5`
are not written alike.

**"If `rfl` fails, the equation is false."** It means that computing did not show it. Most true equations are of
this sort.

**"The checker should just try harder."** For numbers it could, and `omega` does. In general no procedure can
decide whether two functions agree everywhere. So the line between what is computed and what is proved has to be
drawn somewhere, and it is better if it is easy to predict.

**"A path is a sequence of steps."** The word suggests it, and `∙` does chain equations. But a path is one function
on a line. What is between its ends has no meaning for a program.

**"Shut definitions are a nuisance, so I open them all."** You can: one `unfolding` line lists them. The goals will be
longer, and the proofs will break when a body changes. Try to prove a lemma first.

**"Two equal things have the same speed."** Equality says nothing about cost. `sum` and `tally 0` are equal. One of
them may need a stack as deep as the list is long.

## Summary

- Definitional equality is what computing shows. Propositional equality is a statement with a proof.
- To predict what computing shows, ask what the computation waits for. If it waits for a variable, it is stuck.
- An equation can be used in one way: whatever holds of one side holds of the other. `subst`, `▸` and `rw` are three
  forms of this.
- In Lean equality is a data type with one constructor. In AnTT it is a path, a function on a line with two ends.
- Functions that agree everywhere are equal. AnTT builds the proof, and Lean derives it from an axiom.
- A shut definition keeps goals short and proofs independent of the body. Open it to prove its laws, and then use the
  laws.
- Specify with the definition that is easy to reason about, program with the one that is fast, and prove that they
  agree.

## Exercises

1. Predict, for the unary numbers, which of these `refl` proves: `n + 2 ≡ suc (suc n)`, `n * 1 ≡ n`,
   `length (x ∷ xs) ≡ suc (length xs)`, `length (xs ++ []) ≡ length xs`. Then ask AnTT or Lean.
   *Hint:* `n * suc m` is defined as `n * m + n`. Compute `n * 1` by hand, and look closely at where the zero ends up.
2. `leibniz` starts from properties that pass from `a` to `b`. Show that they then also pass from `b` to `a`, without
   using the equation.
   *Hint:* choose for `P` the property "whatever holds of me holds of `a`".
3. Write `along₂` for a function of two arguments: from `a ≡ a'` and `b ≡ b'` to `f a b ≡ f a' b'`.
   *Hint:* one `λ i`, and both paths at the same point.
4. Prove `tally so_far (xs ++ ys) ≡ tally (tally so_far xs) ys` without using `sum`. What does it say about a loop that
   is interrupted and resumed?
   *Hint:* two clauses. In both, let AnTT compute before you decide what is missing.
5. Write `reorder` without `subst`, by taking the pair apart and putting it together again. Which of the two versions
   would you rather read? Would the same trick have worked for `swap` in Chapter 5?
   *Hint:* the evidence is an equation, and `∙` appends another one. For the last question, ask where the length of a
   `Vect` is stored.
6. Give the users of `withTip` a lemma that lets them prove `withTip 1000 = 1100`, without `@[expose]`. Have you given
   away more than you wanted?
   *Hint:* the shortest such lemma has the body on its right side. Try to find one that says less and is still enough
   for amounts that are divisible by ten.
