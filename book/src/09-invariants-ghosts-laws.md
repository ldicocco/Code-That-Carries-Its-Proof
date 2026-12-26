<!-- verified: rattle 3237c14 -->
# Invariants, Ghosts and Laws

"This field is always sorted. Do not change it without calling `rebuild`." Every code base has
such comments. They state a property that the types do not, and that the code around them needs in
order to be right. They are obeyed until someone who has not read them, a new colleague or a model
with a limited context, adds a method.

Rust offers one defense, privacy. Keep the field private, and only this module can break the rule.
That narrows the search for the culprit, and it says nothing about what the rule *is*. A type with
an invariant says it, in a form that a machine holds everyone to.

There is a second kind of comment, and it is worse, because it is not even in your code base. The
documentation of Rust's `Ord` explains in prose what a comparison must satisfy. Your `cmp` may
violate it, everything compiles, and the sort of the standard library does something that nobody
can predict. This, too, can be said to a machine. It is the same idea, applied to a trait instead
of a struct.

Chapter 7 gave types a meaning, and Chapter 8 gave functions one. Here we take what is left:
structs whose fields depend on each other, traits, and closures. In each case the answer is a
piece of data that exists only for the proof. Rattle calls it a **ghost**.

**In this chapter you will learn:**

- how a field that does not exist at run time can carry a proof
- when an invariant must hold, and when it may be broken for a moment
- how a ghost value lets a contract speak of something that the program has forgotten
- what the laws of `Ord` are, and what Rust's sort does when they are broken
- how a trait can carry a specification, so that generic code is proved once
- how a closure's contract travels through a higher-order function

## A field for the proof

A receipt has lines and a total. One could calculate the total every time, but the display at the
till asks for it after every key, so somebody has decided to store it:

```rattle
{{#include ../../code/rattle/ch09_receipt/src/receipt.rt:type}}
```

The third field is a **ghost field**. It has a name and a type like the others, and its type is a
proposition, `total ≡ sum lines`. So its value is a proof. You have seen this shape before. In
Chapter 5 a pair of a value and a proof about it was a subset, and in Lean one writes it as a
structure:

```lean
{{#include ../../code/lean/Book/Ch09/Lawful.lean:receipt}}
```

There is no way to make a `Receipt` in Lean without giving `adds_up`, and none to have one without
being able to use it. The same holds in Rattle, with two differences. The proof is not passed
around by hand, since the compiler asks for it as a goal. And the field takes no space, since it
is not in the program at all.

So a ghost field is a deal with two sides, just as a contract is. **Whoever builds or changes a
receipt has to prove it. Whoever holds one may use it.** Here is the use:

```rattle
{{#include ../../code/rattle/ch09_receipt/src/receipt.rt:model}}
```

The model is the list of lines, and it forgets the total, since the total says nothing that the
lines do not. Now look at the last of the methods:

```rattle
{{#include ../../code/rattle/ch09_receipt/src/receipt.rt:methods}}
```

`total` returns a field, in one step, and promises the sum of a list that it does not look at. The
reason is the invariant. A caller learns nothing of the field. For the caller there is a list, and
a number that is its sum. If you decide tomorrow to calculate the total on demand, no contract
changes.

This crate needs a proof file, since Rattle's lemmas know nothing about our `sum`, which comes
from the AnTT library of Chapter 4:

```antt
{{#include ../../code/rattle/ch09_receipt/proofs/Lib.antt:lemmas}}
```

Three facts about sums. That is all, and none of them mentions a receipt. `with_last` is from
Rattle's library and says that a list with a last element is the rest and that element. Given
these, the default tactic proves every method. This is typical. An invariant about numbers alone
costs nothing, and one about a function of your own costs a few lemmas about this function, once.

### Who forgets, and what happens

Two changes that go wrong:

```rattle
{{#include ../../code/rattle/refused/ch09_half/src/lib.rt:half}}
```

The compiler refuses both with the same goal. This is the first:

```text
{{#include ../../code/rattle/output/ch09_half.txt:14:15}}
```

The name of the goal is `invariant_of-receipt`, and what it asks for is the invariant of the new
lines and the old total. No clause of `add` says that a receipt has to add up. Nobody who writes
such a function has to know that there is a rule. The type knows it, which is the difference to
the comment.

> [!TIP]
> When you give code to a model, the invariants of the types are the part of your knowledge that
> does not have to be in the prompt. If the model has not been told, the goal tells it.

### For a moment it is false

`add` has two statements. Between them, the receipt is wrong:

![The receipt before, between and after the two statements of add. The state in the middle violates the invariant.](../images/ch09-moment.svg)

This is unavoidable. A program changes one field after the other, and a rule about both is broken
in the middle. If the rule had to hold after every statement, nothing could be changed.

So *when* must it hold? Rattle's rule is: as late as possible. The compiler asks for the invariant
when somebody else could see the value. That is when the value is used as a whole, passed to a
function, returned or lent, and when a borrow that has changed it ends. Until then, the function
that changes the fields is alone with them. Here is a function that is not alone:

```rattle
{{#include ../../code/rattle/refused/ch09_early/src/lib.rt:early}}
```

It hands the receipt to another function between the two statements. The body is right in the end,
and the compiler refuses the line with `print`:

```text
{{#include ../../code/rattle/output/ch09_early.txt:15:16}}
```

It is right to do so, since `print` has a receipt in its hands and may use what is promised about
receipts. Move the line down by one, and the crate is accepted.

You know this kind of rule. The borrow checker enforces that nobody else looks at a value while
you hold `&mut`. The invariant uses this. While you hold the only reference, nobody can tell that
the rule is broken, and before you give the reference back, you have to restore it. In a language
where other references may exist, a verifier has to work much harder at this point. Here it comes
from the ownership that Rust has anyway.

### Too weak and too strong

Where does an invariant come from? There is a simple procedure, and it begins at the end. Write
the contracts first. Then look at the methods that only read, such as `total`, and ask what they
rely on. That is the invariant. Then look at the methods that change something, and ask whether
they can keep it.

Both steps can fail, and they fail differently. Suppose we had written `total ≤ sum lines`. This
is true for every receipt, and all methods that change something could prove it, but `total` could
not prove its contract. The invariant is **too weak**, and you notice it where the value is read.
Now suppose that we had written `length lines ≤ 3`, since the test receipts have three lines. Then
`add` cannot prove it, and you notice it where the value is changed. The invariant is **too
strong**, and either it is wrong, or `add` has to require something (Exercise 1).

Between the two there is often some room. Then the advice from Chapter 7 holds again: say what the
readers need, and no more. Every word in an invariant has to be proved again at each change.

Two things an invariant cannot say. It speaks of the fields as they are now, so it knows no
history. For this we need a snapshot, two sections from here. And it speaks of one value. "No two
tables have the same number" is no invariant of a table. It belongs to the type that holds all
tables, if there is one. If there is none, this is a good reason to introduce it.

## One type, two views

A receipt has a rule that connects its fields. In the next example the rule and the model work
together. Kitchens put the slips of finished orders on a spike, one on top of the other. We store
them in an array of eight places:

```rattle
{{#include ../../code/rattle/ch09_spike/src/spike.rt:type}}
```

The model says *which* list this is: the first `len` slips. The invariant says that there *are* so
many. One without the other would be of little use. Without the invariant, the model of a spike
with `len` 12 would be a list of eight slips, and every contract about lengths would be wrong.

The methods:

```rattle
{{#include ../../code/rattle/ch09_spike/src/spike.rt:methods}}
```

A client reads three contracts about lists. It does not learn that there is an array, that slips
lie in it, or that `pop` erases nothing. `pop` only moves the mark. The old number is still in the
array above the mark, as with every stack of this kind. The model ignores it. So the following
function promises that nothing has changed, although one place in the array has:

```rattle
{{#include ../../code/rattle/ch09_spike/src/spike.rt:same}}
```

This is what Chapter 7 meant by "equal": equal for everyone who can only use the methods.

The method is much older than Rattle, and is usually traced back to a paper by C. A. R. Hoare from
1972. Give the abstract value as a function of the concrete one, state the invariant of the
representation, and prove each operation against both. Today it is called **data refinement**, and
you have now seen all of it.

The other verifiers of Chapter 17 work in the same way. Verus has functions that are marked as the
type invariant of a struct, and Creusot has a trait `Invariant` with one logical function, beside
its trait for models. What differs is where the invariant is written, next to the fields or in an
`impl`, and how the exact moments are chosen at which it is asked for.

One of the proofs was not automatic. For `test_the_spike` the tactic knows that `old ++ [13]` is
`new ++ [result]`, and it does not see that `old` is `new`. The lemma took five lines:

```antt
{{#include ../../code/rattle/ch09_spike/proofs/Lib.antt:proof}}
```

There is another way to get rid of it, and it is worth thinking of first. If `pop` said
`self.new ≡ take (length self.old - 1) self.old`, callers would get an equation for the new list,
instead of having to solve for it. The two contracts say the same thing. For the one who uses them
they are not equally good.

## Ghosts that remember

A program forgets. When you have spent 23 euros of a voucher, the program knows what is left, and
not how much there was. A contract may need it.

```rattle
{{#include ../../code/rattle/ch09_ghosts/src/main.rt:voucher}}
```

`Seen<u32>` is a **snapshot**. `Seen::of(&cents)` takes a value and keeps it for the proof, and
`issued.1` in a clause is that value. At run time there is nothing. The program prints the size of
a voucher as 4, the four bytes of `left`.

With the snapshot, the type can say that a voucher never holds more than it was sold for.
`give_back` cannot break this, whoever calls it, because its caller has to show that the sum does
not exceed the issued amount. Note the clause `same` in `pay`. A snapshot is a field, so a
function with `&mut self` could replace it by another one. The contract says that it does not.

The second half of the invariant, `issued.1 < 2 ^ 32`, is there because of a refusal. Without it
Rattle does not prove that the sum in `give_back` fits. It found a voucher that was sold for
4,294,967,296 cents. There is no `u32` with this value, but `issued.1` is a natural number, and
nobody had said that it came from a `u32`. For real fields the compiler knows the range of their
type. For what a snapshot remembers, you have to say it.

### A ghost argument

Functions can have ghosts as well. Consider a menu for a group, where the bill was made by
multiplying, so it can be divided without a rest:

```rattle
{{#include ../../code/rattle/ch09_ghosts/src/main.rt:each}}
```

`share` has a **ghost parameter** `each`. The contract says: if there is a number `each` such that
the total is `guests * each`, then the result is that number. The code never sees it. The caller
has to provide it, and since it is not in the program, it is given in a proof file,
`proofs/Invariants.antt`:

```antt
{{#include ../../code/rattle/ch09_ghosts/proofs/Invariants.antt:7:8}}
```

Is this better than `ensures { result ≡ total / guests }`? For this function, hardly. It shows the
principle. "There is a number such that" is an existential, and a ghost parameter lets the caller
name the witness. The contract then talks about this number, which means something in the caller's
world, 24.50 a head, and not about a quotient. Loops over nested data and locks need such
witnesses often, and there you cannot do without (Chapter 13).

Other verifiers have the same. Verus writes `Ghost<T>` for a value that is only there for the
proof. In Lean, no mark is needed for the simple cases, since proofs and types are erased from
compiled programs anyway.

> [!NOTE]
> A ghost may look at the program, and the program may not look at a ghost. If
> `if issued.1 == left` were allowed, removing the ghosts would change what the program does, and
> the proof would be about a program that nobody runs. Every language with ghosts has a check for
> this direction.

## Laws

Now for the trait. This is a wine list on which some prices are still missing, in ordinary Rust:

```rust
{{#include ../../code/rust/examples/ch09_unlawful.rs:type}}
```

It is reasonable at first sight. Two prices are compared, and without two prices there is nothing
to compare, so we call the wines equal. Code of this kind is everywhere. The most common form is
`a.partial_cmp(&b).unwrap_or(Ordering::Equal)` for floating-point numbers.

The program sorts a list of five, a list of 21 and one of 200:

```rust
{{#include ../../code/rust/examples/ch09_unlawful.rs:main}}
```

```text
{{#include ../../code/rust/output/ch09_unlawful.txt}}
```

The three lines are worth a minute. The list of five comes back as it was. It begins with 30 and
ends with 10, and the sort considers it sorted, since every item is "equal" to its neighbor. With
21 wines the program panics. With 200 it neither sorts nor complains.

None of this is a bug in the standard library. Its documentation says that the function *may*
panic if the implementation of `Ord` is not a total order, and otherwise the order of the result
is unspecified. Until 2024 it did not panic, and then Rust 1.81 got faster sorting algorithms,
which notice some of these cases. The release notes warned about it, and several projects learned
in this way that one of their comparisons was wrong.

What was violated? If 30 equals "no price" and "no price" equals 10, then 30 should equal 10. This
is a **law** of orders. A sort compares each item with a few others and concludes the rest, and
the laws are what it uses to conclude.

### Laws as a type

The laws are propositions about a function. So we can write them down as a type, and an order is a
function together with a proof of them. In Lean:

```lean
{{#include ../../code/lean/Book/Ch09/Lawful.lean:lawful}}
```

`cheaper` is the comparison of our wines, as a function that tells whether `a` may stand before
`b`. The theorem says that it is not lawful, and the proof consists of the three wines. Now look
at who needs the laws. This is a sort by insertion:

```lean
{{#include ../../code/lean/Book/Ch09/Lawful.lean:sort}}
```

It takes any function `before`. It runs, and it returns something. The laws appear in the theorem
about it, as a hypothesis:

```lean
{{#include ../../code/lean/Book/Ch09/Lawful.lean:sorted}}
```

The function does not ask for laws, and its correctness does. That is exactly the situation in
Rust, except that Rust has no place for the second sentence. (The proof of `insert_sorted` uses
both laws, `total` for `x` and the first item, and `trans` for `x` and all the others. Leave one
out of the list and `grind` fails.) TPO, Chapter 14, made the same point about monoids.

Lean's own library keeps both. The class `Ord` has the function and nothing else, and separate
classes such as `Std.TransOrd` and `Std.LawfulEqOrd` say what is true of it. A program can sort
with any `Ord`, and a theorem asks for the lawful ones.

### What Rattle asks for

In Rattle, the laws belong to the trait. `PartialEq`, `Eq`, `PartialOrd` and `Ord` have ghost
members, among them these four of `Ord` (from Rattle's library, Apache 2.0):

```rattle,ignore
ghost cmp: { Self → Self → specs.cmp.Ordering };
ghost total: { specs.cmp.IsTotalOrder cmp };
ghost matches_partial_cmp: {
    (x y : Self) → Self-PartialOrd.partial_cmp x y ≡ Some (cmp x y)
};
ghost matches_eq: { (x y : Self) → Self-PartialEq.eq x y ≡ specs.cmp.is_eq (cmp x y) };
```

The first says which function on models `cmp` computes. The second is the laws, and the last two
say that the four traits agree with each other, which is also only prose in Rust's documentation.

A derived `Ord` comes with all of it. If you write one by hand, you have to provide the members.
This is a list of bookings, ordered by the time at which they begin:

```rattle
{{#include ../../code/rattle/ch09_order/src/main.rt:type}}
```

The functions go into `specs/Impls.antt`, and the proofs into `proofs/Impls.antt`. Here is the law
of the order:

```antt
{{#include ../../code/rattle/ch09_order/proofs/Impls.antt:total}}
```

One line: numbers are ordered, so things are ordered that are compared by a number. The other laws
follow from this one with equally short proofs. Most orders that people write are of this kind, a
comparison by one key and then by another, and there is a lemma for each step (Exercise 4).

Try the same with the wines, and the compiler stops before it looks at any function:

```text
{{#include ../../code/rattle/output/ch09_unlawful.txt:19:23}}
```

We could look for the proof for a long time. There is none, and we can prove that, too:

```antt
{{#include ../../code/rattle/refused/ch09_unlawful/proofs/Impls.antt:broken}}
```

The laws are not a tax for its own sake. In exchange, the contract of `sort` promises that the
result *is sorted*, without an "if". And `<` can be used in proofs:

```rattle
{{#include ../../code/rattle/ch09_order/src/main.rt:later}}
```

The body uses the operator `<` of our own type, and the tactic concludes something about minutes.

> [!NOTE]
> If a type has two sensible orders, Rust makes you wrap it in a second type. Rattle has **named
> impls**, such as `impl Ord for Booking as ByTable`, and a function can be given either one. Two
> orders on one type, each with its laws, are two things to prove. For a set or a map the order
> becomes a part of its type, for a good reason: a set that was built with one order and searched
> with the other may not find what is in it. Rattle's documentation lists a few corners in which
> the default order is still used where one would expect the named one.

## Traits that specify

The ghosts of `Ord` are nothing special. Your own traits can have them. Here everything that has a
price says which one:

```rattle
{{#include ../../code/rattle/ch09_priced/src/main.rt:trait}}
```

`cents` is a specification that each impl fills in, and `modest` is a law. `price` has a contract
in terms of `cents`. A dish implements it:

```rattle
{{#include ../../code/rattle/ch09_priced/src/main.rt:impl}}
```

The law is a proof, so it does not stand here but in `proofs/Impls.antt`:

```antt
{{#include ../../code/rattle/ch09_priced/proofs/Impls.antt:modest}}
```

Now to the reward. This code knows nothing about dishes:

```rattle
{{#include ../../code/rattle/ch09_priced/src/main.rt:generic}}
```

It is proved once, for every type that will ever implement `Priced`. In the clauses,
`A-Priced.cents` is the function that the impl for `A` has given. When somebody calls `cheaper`
with dishes, the contract speaks about the prices of dishes.

And `price_of_two` needs the law. Without `modest`, the sum may not fit:

```text
{{#include ../../code/rattle/output/ch09_priced_refused.txt:10:10}}
```

There are two ways out. A `requires` on `price_of_two` would put the burden on every call. The law
puts it on every *type*, once, and most types can discharge it without effort. This is the fourth
place for a burden, after the three of Chapter 8.

The counterpart in Rust is a comment above the trait, and in Lean it is a class with proofs as
fields:

```lean
{{#include ../../code/lean/Book/Ch09/Lawful.lean:priced}}
```

The two correspond line by line, with one difference that says much about the two languages. In
Lean the specification and the function live in one world, and `price_is` has to connect a
`UInt32` with a `Nat`. In Rattle, `cents` lives in the world of the clauses and `price` in the
world of the machine, and the contract is the bridge.

### Closures

A higher-order function calls code that it does not know, which is a trait bound once more.
`FnOnce`, `FnMut` and `Fn` have two ghost members, `pre` and `post`, the contract of the closure:

```rattle
{{#include ../../code/rattle/ch09_closures/src/main.rt:checkout}}
```

`checkout` takes a rule for a discount. It requires whatever the rule requires of this bill, and
ensures whatever the rule ensures. So its contract has no content of its own. It passes on the
contract of its argument. Now two callers:

```rattle
{{#include ../../code/rattle/ch09_closures/src/main.rt:callers}}
```

In a closure, the clauses stand between the result type and the body. The first closure is only
right for bills that are at least as large as the voucher. It says so, and `with_voucher` proves
it for the bill that it hands over. (`voucher.now` is needed because the closure captures
`voucher` by reference.) The second one requires nothing.

Neither `checkout` nor its proof was changed for these two, and no information was lost.
`with_voucher` ends with an exact equation. For Rust programmers, this is the part of the chapter
that pays off most often, since iterators, `map` and `sort_by` are all functions of this kind.

If a function calls its argument many times and does not want to prove a `pre` for each call, it
can add the bound `F: Unconditional`. Then it accepts only closures without a `requires`.

## Putting it together

Look back at what the ghosts of this chapter have in common:

| Ghost | Who gives it | Who uses it | In Rust it is |
|---|---|---|---|
| field `adds_up` | who builds or changes the value | who holds the value | a comment, privacy |
| `Seen` | who builds the value | clauses and invariants | a copy, or nothing |
| parameter `each` | the caller | the contract | nothing |
| member `cents` | the impl | the trait's clauses, generic code | documentation |
| law `total`, `modest` | the impl | generic code | documentation |
| `pre`, `post` | the closure | who calls it | a comment |

Every row is a sentence of prose that has become a part of a type. That is what Chapter 5 called
types that mention values, in the places where Rust programs need them. And every row has two
sides. Someone has to prove it, and someone may rely on it. If you find a rule in your code base
that has only one side, it is a wish.

The main function of the receipt shows how far this carries. The contract states the exact number,
and the compiler computes it from the contracts of the methods alone:

```rattle
{{#include ../../code/rattle/ch09_receipt/src/main.rt:main}}
```

## Common confusions

**"An invariant always holds."** It holds whenever somebody can look. In the middle of a method it
may be false.

**"The invariant is checked at run time, like a `debug_assert!`."** Nothing of it is in the
program. It is proved at the places where the value is changed.

**"Privacy makes invariants unnecessary."** Privacy limits who can break the rule. It does not say
what the rule is, and it does not stop the methods of the module itself, which is where the
mistakes are made.

**"If the model says it, the invariant is superfluous."** The model says which value this is. The
invariant says that it is one. The spike needs both.

**"My `Ord` compiles, so it is an order."** It has the type of a comparison. Whether it is an
order is a statement about all triples of values.

**"A ghost costs a little memory."** It costs none, and no time. It costs a proof.

## Summary

- A ghost field is a proposition about the other fields. Whoever changes the value proves it, and
  whoever holds the value may use it.
- An invariant has to hold when others can see the value. Between two statements of the function
  that has the only reference, it may be false.
- Model and invariant belong together. Clients see the model, and the representation can change
  behind it. This is data refinement.
- Snapshots and ghost parameters let contracts mention what the program has forgotten or never
  knew.
- `Ord` has laws. If they are broken, Rust's sort returns nonsense or panics. In Rattle a
  handwritten impl owes a proof of them.
- A trait with ghost members is a specification. Generic code is proved against it once, for all
  impls.
- A closure's contract is a pair of ghosts, `pre` and `post`, which higher-order functions pass
  on.

## Exercises

1. The paper roll of the printer is short, so a receipt may have at most 100 lines. Give `Receipt`
   a second ghost field that says so. Which methods have a new goal, and which of them can prove
   it?
   *Hint:* only one needs a new clause. Think about why `cancel_last` does not.
2. Write `peek(&self) -> u16` for the spike, which returns the top slip and leaves it there. Then
   break the body in two ways, and see which goals fail.
   *Hint:* `self.now` is a front part and the result. One wrong body fails on the bounds, the
   other one on the promise.
3. A machine gives out tickets with rising numbers. Write the type `Tickets` with a snapshot of
   the first number, and `tear(&mut self) -> u32`. The contract should say that the result is at
   least the first number and less than the next one.
   *Hint:* the invariant is `first.1 ≤ next`. Do not forget to say that `first` stays the same.
4. Order the bookings by time and then by table. `eq` has to change as well (why?). Prove the law
   again.
   *Hint:* in the body `then`, in `specs/Impls.antt` `cmp.and_then`, and for the proof
   `laws.then_total`, which takes the laws of the two parts.
5. Some dishes can be ordered as a half portion. Implement `Priced` for `struct Half<T>(T)`, for
   every `T: Priced`. Then explain why the same does not work for a pair of dishes.
   *Hint:* the law for `Half<T>` follows from the law for `T`, which the proof gets as an
   argument, `T-Priced.modest`.
6. Repair the wine list in Lean. Wines without a price come last. Prove `Lawful` for the new
   function.
   *Hint:* four cases in the function. In the proofs, `cases` on every wine and then `simp` and
   `omega`.
