<!-- verified: rattle 3237c14 -->
# Chapter 17 · Verifying Rust in Place

Rattle asks you to leave Rust. For most readers that ends the discussion. You have forty thousand
lines in a repository, a dozen people who can read them, and a release on Thursday. Nobody is
going to rewrite the till in another language because its compiler checks proofs.

You do not have to. Several tools take Rust as it is, or nearly, and prove things about it today.
They work on the crate that you have, one function at a time if you like. If one idea from this
book reaches your work next month, it will probably come through one of them.

This chapter gives four of them the same function. Each has another idea of where the statement
belongs, who should do the proving, and how a loop is dealt with. Along the way one of them will
find a fault in the function, and it is not the function that was meant to be wrong.

**In this chapter you will learn:**

- how to check a function for *every* input up to a bound, without writing a proof
- how contracts and invariants look when they stand in ordinary Rust, and how an SMT solver uses
  them
- two ways to speak about a `&mut` that has been given away: a value from the future, and a
  function
- how a Rust function becomes a Lean function, and Chapter 1's theorem a theorem about Rust
- what each tool trusts, and what a refusal by it tells you
- how to choose one of them for a crate that you already have

## One function, three questions

Chapter 1 split a bill in Lean, with a function that returns a list. In a till you would write it
differently. The places at the table exist already, and the function fills them in. Chapter 16 proved
such a function in Rattle, and here it is in Rust:

```rust
/// Splits a bill, one share for each place. The first places pay one cent more.
pub fn split_into(total: u32, shares: &mut [u32]) {
    let guests = shares.len() as u32;
    let share = total / guests;
    let extra = total % guests;
    let mut i = 0;
    while i < shares.len() {
        shares[i] = if (i as u32) < extra { share + 1 } else { share };
        i += 1;
    }
}
```

The arithmetic is that of Chapter 1. New are the things that make it Rust: a slice that is changed
in place, an index, numbers of 32 bits that can overflow, and a conversion with `as`. The version
that is wrong comes along as well:

```rust
/// Divides and forgets the remainder.
pub fn naive_into(total: u32, shares: &mut [u32]) {
    let guests = shares.len() as u32;
    shares.fill(total / guests);
}
```

The statement is the one from Chapter 1, too. No cent is lost, and no two shares differ by more
than one cent. `Fair` also said that there is one share for each guest. Here the type
says it: a `&mut [u32]` lets you change what is in the slice, and not how long it is.

If you come from Chapter 16, you miss something: the limit on the number of places. We had
forgotten it when we wrote this version, and the comment does not mention it either. Watch which of
the four tools notices.

For every tool we ask the same three questions.

1. **Where does the statement live?** In a test, in the source beside the function, or in a file
   of its own?
2. **Who proves it?** A program that needs no help, a solver that needs hints, or a person?
3. **What do you trust when it says yes?**

One answer is common to all four. They do not read your file themselves. They let rustc resolve
the names, infer the types and check the borrows, and start from what it has produced. This saves
them a Rust front end each, and it gives them something that a verifier for C has to fight for. In
`split_into` nothing can change `total` while the loop writes to `shares`. In C the two might
overlap in memory, and a proof has to say for each pair of pointers that they do not. Here the
borrow checker has said it already.

![Four roads from one function. What is red has to be right, or the answer means nothing.](../images/ch17-roads.svg)

## Kani: every input, up to a bound

Kani is the one to begin with, because it looks like something that you know. You write a test:

```rust
/// The largest table that we look at.
const MOST: usize = 4;

fn check(split: fn(u32, &mut [u32])) {
    let total: u32 = kani::any();
    let guests: usize = kani::any();
    kani::assume(0 < guests && guests <= MOST);
    let mut room = [0; MOST];
    let shares = &mut room[..guests];

    split(total, shares);

    let sum: u64 = shares.iter().map(|&share| u64::from(share)).sum();
    assert!(sum == u64::from(total), "no cent is lost");
    let (least, most) = (shares.iter().min(), shares.iter().max());
    let close = least
        .zip(most)
        .is_some_and(|(least, most)| most - least <= 1);
    assert!(close, "no two shares differ by more than one cent");
}
```

What makes it more than a test is `kani::any()`. A property test would draw a random number at
this place. `any` stands for *all* of them at once. `kani::assume` then cuts away the cases that
are not meant. After these lines `total` is each of the four billion values that a `u32` has, and
`guests` is each number from one to four.

A **harness** is a function that Kani starts from, much like a `#[test]`:

```rust
#[kani::proof]
#[kani::unwind(5)]
fn split_into_is_fair() {
    check(split_into);
}

#[kani::proof]
#[kani::unwind(5)]
fn naive_into_is_fair() {
    check(naive_into);
}
```

The two attributes disappear in an ordinary build. The file stands behind `#[cfg(kani)]`, and the
crate does not depend on anything. You run it with `cargo kani`:

```text
VERIFICATION RESULT:
 ** 0 of 2708 failed (247 unreachable)

VERIFICATION:- SUCCESSFUL
```

This took less than ten seconds. What are the 2,708 things that did not fail? Our two assertions
are two of them. The others were added by Kani: that no addition overflows, that no division is by
zero, that every index is inside the slice, that every pointer in the parts of the standard
library that we use is valid. You asked for two properties and got the absence of panics along
with them.

### How it does that

Kani is a **bounded model checker**. It takes the program after rustc has checked it, replaces the
loop by as many copies of its body as you allow, and arrives at a program without loops. Such a
program is one large formula about bits. The question "is there an input for which an assertion
fails?" becomes the question whether a formula can be made true, and solvers for that have a long
history in the design of chips.

There is no invariant here and no lemma. That is the attraction. The solver either finds values,
or it shows that there are none, and in the first case you can look at them. This is what
`naive_into` gets:

```text
VERIFICATION RESULT:
 ** 1 of 2745 failed (249 unreachable)
Failed Checks: "no cent is lost"
 File: "src/proofs.rs", line 19, in proofs::check

VERIFICATION:- FAILED

Concrete playback unit test for `proofs::naive_into_is_fair`:
/// Test generated for harness `proofs::naive_into_is_fair`
///
/// Check for `panic`: ""no cent is lost""

#[test]
fn kani_concrete_playback_naive_into_is_fair() {
    let concrete_vals: Vec<Vec<u8>> = vec![
        // 4294967281
        vec![241, 255, 255, 255],
        // 2ul
        vec![2, 0, 0, 0, 0, 0, 0, 0],
    ];
    kani::concrete_playback_run(concrete_vals, naive_into_is_fair);
}
```

Two people split 4,294,967,281 cents, which is an odd number. The counterexample comes as a unit
test that you can paste into your crate and step through with a debugger. It is hardly the example
that a colleague would have chosen, who would have said "one cent for two". The solver looks for
*a* value, and has no idea of a nice one. It may still find one by chance. The output above is
from a computer with an arm64 processor. On one with an x86-64 processor, the same version of Kani
refused the function for the same reason, and its example was one cent for three guests. If you
compare such an output in a test, compare the verdict and not the values.

### The bound

The number in `#[kani::unwind(5)]` is one more than the largest number of rounds, as the last copy
has to find out that the loop is over. Suppose that you get it wrong and write 4:

```text
VERIFICATION RESULT:
 ** 1 of 2708 failed (2707 undetermined)
Failed Checks: unwinding assertion loop 0
 File: "src/lib.rs", line 13, in split_into

VERIFICATION:- FAILED
[Kani] info: Verification output shows one or more unwinding failures.
[Kani] tip: Consider increasing the unwinding value or disabling `--unwinding-assertions`.
```

It does not say that all is well. It says that the loop may go on, and that everything else is
undetermined. A bound that is too small for the harness is noticed.

There is a second bound that nobody notices, and you have written it yourself: `MOST`, four
guests. The verdict is about tables of up to four, and nothing in the line `SUCCESSFUL` reminds
you of that. Is it a serious restriction? Often not. A mistake in such a loop shows with one
guest, or with two, or with as many guests as there are cents left. Daniel Jackson, the author of
the modeling language Alloy, calls this the *small scope hypothesis*: most mistakes have a small
example. It is a good rule of thumb, and we are about to meet an exception.

You could raise the bound, and it costs. With two guests the solver needs one second, with four it
needs four, with six 29, with eight 81, and with sixteen fourteen minutes. Exercise 4 looks for
the reason. The way out is to give the loop an invariant, as the next section does for Verus. Kani
can use one, in place of the copies. The feature has to be switched on with `-Z loop-contracts`,
and its documentation lists it among the experimental ones.

### What it does not see

Kani reads `unsafe` code as well as any other. It follows raw pointers and reports an access
outside of an allocation. This makes it the first thing to try on an `unsafe` block that you have
inherited. It does not see everything, and its documentation is frank about it. Data races, the
rules about aliasing pointers and the production of invalid values, such as a `NonZeroU32` that is
zero, are not reported. Concurrent programs are "currently out of scope", and inline assembly is
not supported.

It has been used on a large scale. There is a fork of the Rust repository whose only purpose is to
verify the standard library, piece by piece, by a public list of challenges. Kani is one of the
tools accepted there.

> [!TIP]
> If you try one thing from this chapter, try this one, on a function that parses input or
> computes an index. Write what you would write for a property test, with `any` where the random
> number was. If you get a counterexample, you have gained a unit test.

## Verus: the statement beside the code

Verus goes the other way. There are no bounds, so somebody has to say why the loop is right for
any number of rounds, and that is you.

A program for Verus is Rust inside a macro, `verus!`. It has three kinds of functions. An ordinary
one is compiled. A `spec fn` is mathematics and exists only for statements. A `proof fn` is a
lemma. The last two are gone from the executable, like a ghost in Rattle. Here is the statement:

```rust
/// What was collected, in cents. An `int` has no largest value.
pub open spec fn sum(shares: Seq<u32>) -> int
    decreases shares.len(),
{
    if shares.len() == 0 { 0 } else { sum(shares.drop_last()) + shares.last() }
}

pub open spec fn fair(total: u32, shares: Seq<u32>) -> bool {
    &&& sum(shares) == total
    &&& forall|i: int, j: int|
        0 <= i < shares.len() && 0 <= j < shares.len() ==> shares[i] <= shares[j] + 1
}
```

`Seq<u32>` is what a slice looks like in mathematics: a finite sequence, without an address and
without a capacity. `int` is the type of all integers. So `sum` cannot overflow, and we need not
think about whether it does. You know the pattern from Chapter 7, where Rattle has a model for
each type. `shares@` is the model of `shares`.

The contract stands between the signature and the body:

```rust
/// Splits a bill, one share for each place. The first places pay one cent more.
pub fn split_into(total: u32, shares: &mut [u32])
    requires
        0 < old(shares)@.len() <= u32::MAX,
    ensures
        final(shares)@.len() == old(shares)@.len(),
        fair(total, final(shares)@),
```

A `&mut` has two values that matter, the one at the beginning and the one at the end, and the
contract names both, with `old` and `final`. `requires` is what the caller has to prove, `ensures`
what they get.

### The fault in the right version

Why does it say `<= u32::MAX`? Chapter 16 met the same question. A slice is as long as a `usize`
allows, and nobody has a table of four billion. We had written `0 < len` and nothing else. This is what Verus said to that:

```text
note: recommendation not met: value may be out of range of the target type (use `#[verifier::truncate]` on the cast to silence this warning)
  --> refused/no_limit.rs:33:18
   |
33 |     let guests = shares.len() as u32;
   |                  ^^^^^^^^^^^^

error: possible division by zero
  --> refused/no_limit.rs:34:17
   |
34 |     let share = total / guests;
   |                 ^^^^^^^^^^^^^^
```

It is right. `shares.len() as u32` keeps the lowest 32 bits. A slice with exactly $2^{32}$ places
has a length whose lowest 32 bits are zero. The function then divides by zero and panics, although
somebody is there to pay. With $2^{32} + 2$ places it does not even panic. It takes two for the
number of guests, and writes half of the bill into each of the four billion places.

Such a slice takes 16 GiB. For a till this is far-fetched, and a large server has room for many of
them. The function is public, its signature accepts the slice, and its comment does not warn you.
This is the fault that the opening of the chapter announced, and it is of a kind that people
really make: a conversion with `as` that is right for every length they have ever seen.

Kani did not find it, and it could not. We had told it to look at four guests. That is the
exception to the small scope hypothesis. The smallest example has four billion places. But now
that we know what to ask, Kani can answer it as well, without a slice:

```rust
/// No table is empty, says the caller. Nobody has said how large it may be.
#[kani::proof]
#[kani::unwind(2)]
fn how_many_guests() {
    let length: usize = kani::any();
    kani::assume(0 < length);
    assert!(0 < length as u32, "there is somebody to divide by");
}
```

```text
VERIFICATION RESULT:
 ** 1 of 1 failed
Failed Checks: "there is somebody to divide by"
 File: "src/proofs.rs", line 58, in proofs::how_many_guests

VERIFICATION:- FAILED
```

Hold on to this comparison. A bounded check answers the question that you ask, with the bound in
it. A proof has no place for a bound to hide. When a limit is needed, it has to appear in the
contract, where a caller can read it.

### What the solver needs to be told

Here is the body, with the hints:

```rust
{
    let guests = shares.len() as u32;
    let share = total / guests;
    let extra = total % guests;
    proof {
        assert(total == guests * share + extra) by (nonlinear_arith)
            requires guests > 0, share == total / guests, extra == total % guests;
        // A cent is left over only if there are two guests or more.
        assert(extra > 0 ==> share < u32::MAX) by (nonlinear_arith)
            requires total == guests * share + extra, extra < guests;
    }
    let mut i = 0;
    while i < shares.len()
        invariant
            i <= shares@.len() == guests,
            extra < guests,
            total == guests * share + extra,
            extra > 0 ==> share < u32::MAX,
            forall|k: int| 0 <= k < i ==>
                shares@[k] == share + if k < extra { 1int } else { 0 },
            sum(shares@.take(i as int))
                == i * share + if i < extra { i as int } else { extra as int },
        decreases shares@.len() - i,
    {
        let ghost before = shares@.take(i as int);
        shares[i] = if (i as u32) < extra { share + 1 } else { share };
        proof {
            assert(shares@.take(i + 1).drop_last() =~= before);
            assert((i + 1) * share == i * share + share) by (nonlinear_arith);
        }
        i += 1;
    }
    proof {
        assert(shares@.take(shares@.len() as int) =~= shares@);
    }
}
```

The code is that of the beginning. What has been added falls into three groups.

**The invariant.** It says what is true each time the loop comes around: the places below `i` are
right, and their sum is what it should be. Verus checks it like an induction, once before the loop
and once for a round. It forgets everything else that it knew before the loop, and this is why
facts such as `extra < guests` have to be repeated. `decreases` is the measure that makes the loop
end. Chapter 11 shows the same two parts in Rattle.

**Multiplication.** Solvers are good at sums and bad at products of two unknowns. Verus's manual
says that it switches the theory off by default because it is "somewhat unpredictable". Where you
need it, you ask, with `by (nonlinear_arith)`, and hand over the facts that it may use. Chapter 15
told you why such an engine cannot be complete.

**Equality of sequences.** `=~=` asks Verus to show that two sequences are equal by comparing them
place by place. It does not try this on its own.

With that it is done:

```text
verification results:: 6 verified, 0 errors
```

It takes 0.6 seconds, including the start of rustc. We left out one hint at a time, and each time
the proof failed. So the hints are not ornaments, and yet they are only part of the proof. That no index is out of bounds, that `i + 1` fits, that a round keeps
the first `i` places as they are: all this Z3 found alone.

### What a refusal looks like

```text
error: postcondition not satisfied
  --> refused/naive.rs:18:9
   |
18 |           sum(final(shares)@) == total,
   |           ^^^^^^^^^^^^^^^^^^^^^^^^^^^^ failed this postcondition
...
36 |       proof {
   |  ___________-
37 | |         assert(shares@.take(shares@.len() as int) =~= shares@);
38 | |     }
   | |_____- at the end of the function body

verification results:: 3 verified, 1 errors
```

Compare this with Kani's answer to the same function. There is no amount and no number of guests.
The solver has not found an input that fails. It has only given up finding a reason why none does.
For a correct function with a missing hint you see the same message, and it is up to you to find
out which of the two you have. With experience you put in an `assert` here and there, and see how
far Verus follows you. Chapter 15 compared this to a goal in Lean or in AnTT, which shows what is
known and what is missing.

### What you trust

There is no proof term and no kernel. You trust the translation of the program into formulas, and
Z3. The foundations are being studied. In 2026 Travis Hance and three colleagues published
*VerusBelt*, a proof in Rocq that the types on which Verus builds its treatment of pointers,
shared state and borrows are sound. The authors say just as clearly what it does not cover. The
translation "is also entirely trusted code", and the solvers are "not verified or
proof-producing".

What you get in return is range. Verus reasons about threads, atomics and raw pointers in the same
language and with the same automation. It does this by a detour. You do not hand it an old
`unsafe` block. You write the code with types from its library that carry a ghost permission, much
as Chapter 12 does it with separation logic.

## Creusot: a value from the future

Creusot resembles Verus from a distance. You write contracts and invariants beside the code, and
solvers do the proving. Here everything stands in attributes, and the program is ordinary Rust as
soon as you ignore them:

```rust
/// Splits a bill, one share for each place. The first places pay one cent more.
#[requires(0 < shares@.len() && shares@.len() <= u32::MAX@)]
#[ensures((^shares)@.len() == shares@.len())]
#[ensures(fair(total, (^shares)@))]
pub fn split_into(total: u32, shares: &mut [u32]) {
```

```rust
let guests = shares.len() as u32;
let share = total / guests;
let extra = total % guests;
let mut i = 0;
#[variant(shares@.len() - i@)]
#[invariant(i@ <= shares@.len() && shares@.len() == guests@)]
#[invariant(forall<k> 0 <= k && k < i@ ==>
    shares@[k]@ == share@ + if k < extra@ { 1 } else { 0 })]
#[invariant(sum_to(shares@, i@) == i@ * share@ + if i@ < extra@ { i@ } else { extra@ })]
while i < shares.len() {
    let before = snapshot! { shares@ };
    shares[i] = if (i as u32) < extra { share + 1 } else { share };
    proof_assert! { same_start(*before, shares@, i@); true };
    i += 1;
}
```

`fair` and `sum_to` are written much as they were for Verus. The solver needs one lemma, which
says that writing to place `i` does not change the sum of the places before it. Its proof is an
induction, and a recursive function is how you write one:

```rust
/// Places from `n` on have no part in the sum of the first `n`.
#[logic]
#[variant(n)]
#[requires(0 <= n && n <= before.len() && n <= after.len())]
#[requires(forall<k> 0 <= k && k < n ==> before[k] == after[k])]
#[ensures(sum_to(before, n) == sum_to(after, n))]
fn same_start(before: Seq<u32>, after: Seq<u32>, n: Int) {
    if n > 0 {
        same_start(before, after, n - 1)
    }
}
```

`snapshot!` keeps the old state of the slice for the proof, and `proof_assert!` calls the lemma.
Creusot translates the whole into the language of Why3, a platform on which several verifiers have
been built. Why3 cuts the statement into goals and offers each of them to several solvers. Four
are installed here, and it is enough if one of them says yes.

The new sign is `^shares`. It is read "final shares", and it stands for the value that the slice
will have when the borrow is over.

### What does "over" mean?

In `split_into` that seems simple: when the function returns. So why not say "at the end", as
other systems do? Because a borrow can outlive the function that got it:

```rust
/// Lends the last guest's share, so that the caller may change it.
pub fn last(shares: &mut [u32]) -> &mut u32 {
    let end = shares.len() - 1;
    &mut shares[end]
}

/// The last guest pays the tip as well.
pub fn add_tip(tip: u32, shares: &mut [u32]) {
    *last(shares) += tip;
}
```

`last` returns a reference to a place inside the slice. When it returns, nobody has changed
anything. Somebody will, later, through the reference that it has handed out. What should the
contract of `last` say about the slice? At its end the slice is as it was, and that is not what
the caller wants to know. They want to know what their own `+= tip` will do.

Creusot can say it, because it treats a `&mut` as a pair: the value now, and the value at the end
of the borrow.

```rust
/// Lends the last guest's share, so that the caller may change it.
#[requires(0 < shares@.len())]
#[ensures(*result == shares@[shares@.len() - 1])]
#[ensures((^shares)@.len() == shares@.len())]
#[ensures((^shares)@[shares@.len() - 1] == ^result)]
#[ensures(forall<k> 0 <= k && k < shares@.len() - 1 ==> (^shares)@[k] == shares@[k])]
pub fn last(shares: &mut [u32]) -> &mut u32 {
    let end = shares.len() - 1;
    &mut shares[end]
}

/// The last guest pays the tip as well.
#[requires(0 < shares@.len() && shares@[shares@.len() - 1]@ + tip@ <= u32::MAX@)]
#[ensures((^shares)@[shares@.len() - 1]@ == shares@[shares@.len() - 1]@ + tip@)]
pub fn add_tip(tip: u32, shares: &mut [u32]) {
    *last(shares) += tip;
}
```

Read the third `ensures`. The last place of the *final* slice is the *final* value of the result.
When `last` returns, neither of the two is known. But whatever they turn out to be, they are
equal. In `add_tip` the borrow ends, `^result` becomes the value that was written last, and from
the equation the slice follows. Creusot proves both functions without another hint.

A value that is named before it exists is called a **prophecy**. There is nothing mystical about
it. Creusot introduces a name for it when the borrow is made and knows nothing of it. When the
borrow ends, it adds the equation "the current value is the final one". You do the same when you
write *x* for a number that the third line of a problem will determine.

The idea comes from *RustHorn*, in 2020, and is attractive because it needs no memory. There are
no addresses, no heap and no question who else might see the slice, only pairs of values. Why is
this right? Because of the borrow checker. While `last`'s reference is alive, nobody else can look
at the slice, and so nobody can catch us with a value that has not been written yet.
*RustHornBelt* has proved it in Rocq.

Care is needed all the same. If a program could *read* a prophecy while it is running, it could do
the opposite of it. A promise like "the final value is one more than the final value" would
follow, and from that, anything. *VerusBelt* calls this a time-travel paradox, and shows how a
prophecy has to be fenced in, so that it cannot happen. Verus's `final` is one as well, and
Verus's manual lists the places where such a value is not allowed.

Rattle can say the same. This function stands in its standard library and lends one slot of a
block (a fragment, Apache 2.0):

```rattle
pub fn at_mut(&mut self, index: usize) -> &mut T
    requires { specs.slot.IsFullAt self.old index }
    ensures value { specs.slot.get_elem? self.old index ≡ Some (Some result.old) }
    ensures writes_back { self.new ≡ specs.slot.set self.old index (Some result.new) }
```

`new` is Creusot's `^`, and the last clause is our third `ensures` and the fifth in one. The
difference lies underneath. Rattle's logic gives each `&mut` a ghost name that tracks its value,
and its authors write that the "lender learns the last value, with no prophecy". There the last
value is something that you receive when the loan is over, like the thing itself. Chapter 7 is
about contracts of this kind.

### A refusal

```text
File "src/lib.rs", line 26, characters 1-50: proof failed
Goal Coma.vc_naive_into: ✘
Error: 1 unproved file
Error: 'why3find prove' failed
```

This is less than Verus tells you. For more there is a graphical program, Why3's own, which shows
each goal with everything that is known. Then you are in something that resembles a proof
assistant. A refusal also takes longer than a proof. The four solvers use up their time on each
goal, and on each part after a split, before Creusot gives up.

What you trust is the translation, Why3 and each of the four solvers, since one is enough to be
believed. The project calls itself "still very experimental software". It is made for data
structures and algorithms, and has some impressive ones to show, such as a SAT solver. Newer
versions have ghost permissions for raw pointers, and among the examples there are linked lists
and a spin lock.

## Aeneas: Rust as a function in Lean

The last tool has no language for statements, and proves nothing. It translates.

Think of what Creusot's pairs mean. If a function that gets a `&mut` can be described by the value
before and the value after, then it is a function from the one to the other. Aeneas takes this
literally. Its companion Charon extracts the program from rustc, and Aeneas makes of it a pure
function in Lean, without a memory:

```lean
def split_into
  (total : Std.U32) (shares : Slice Std.U32) : Result (Slice Std.U32) := do
  let i := Slice.len shares
  let guests ← lift (UScalar.cast .U32 i)
  let share ← total / guests
  let extra ← total % guests
  split_into_loop shares share extra 0#usize
```

Beside it lies the original, line by line. `shares` goes in, and a new `shares` comes out. The
result is a `Result`, since Rust's arithmetic may fail: `total / guests` either gives a number or
an error, and `←` passes the error on. A panic of the Rust program has become a value that you can
speak about. And the loop has become a call:

```lean
@[rust_loop_body]
def split_into_loop.body
  (share : Std.U32) (extra : Std.U32) (shares : Slice Std.U32) (i : Std.Usize)
  :
  Result (ControlFlow ((Slice Std.U32) × Std.Usize) (Slice Std.U32))
  := do
  let i1 := Slice.len shares
  if i < i1
  then
    let i2 ← lift (UScalar.cast .U32 i)
    let share1 ← if i2 < extra
                   then share + 1#u32
                   else ok share
    let s ← Slice.update shares i share1
    let i3 ← i + 1#usize
    ok (cont (s, i3))
  else ok (done shares)
```

This is one round. It gets the variables that change, and returns `cont` with their new values or
`done` with the result. Nobody has written this file, and nobody should change it.

And what becomes of `last`, which returns a reference?

```lean
def last
  (shares : Slice Std.U32) :
  Result (Std.U32 × (Std.U32 → Slice Std.U32))
  := do
  let i := Slice.len shares
  let «end» ← i - 1#usize
  Slice.index_mut_usize shares «end»
```

Two things come back: the number, and a function from a number to a slice. It answers the question
"if you give me back *this* value, what will the slice be?" The caller changes the number and then
calls the function:

```lean
def add_tip
  (tip : Std.U32) (shares : Slice Std.U32) : Result (Slice Std.U32) := do
  let (i, last_back) ← last shares
  let i1 ← i + tip
  ok (last_back i1)
```

There is your loan, without a prophecy. Creusot names the value that will come back, and leaves it
open. Aeneas abstracts over it, as you would with any value that you do not have yet. If you have
read about lenses in a functional language, you have met this pair before.

### The theorem of Chapter 1

From here on you are in Lean, with all that you know from TPO and from the chapters before this
one. In Chapter 1 we proved `split_fair` about a function on lists. It was a model, and no till
runs it. Now there is a Lean function that is made from the Rust text. What is left to show is
that the two compute the same.

The loop needs an invariant, and it is the one that you have seen twice. Where Verus and Creusot
keep an equation about the sum, here it is enough to know what lies in each place. The sum was
dealt with in Chapter 1.

```lean
/-- The places below `i` hold what is due there. -/
def Paid (total guests : Nat) (shares : Slice U32) (i : Nat) : Prop :=
  ∀ k, (_ : k < shares.length) → k < i → (shares.val[k]).val = due total guests k

theorem loop_spec (total : U32) (guests : Nat) (share extra : U32) (shares : Slice U32)
    (long : shares.length = guests) (few : guests ≤ U32.max)
    (share_eq : share.val = total.val / guests)
    (extra_eq : extra.val = total.val % guests) :
    split_into_loop shares share extra 0#usize ⦃ out =>
      out.length = guests ∧ Paid total guests out guests ⦄ := by
  unfold split_into_loop
  apply loop.spec_decr_nat
    (measure := fun (_, i) => guests - i.val)
    (inv := fun (now, i) =>
      now.length = guests ∧ i.val ≤ guests ∧ Paid total guests now i.val)
```

`body x ⦃ r => P r ⦄` is Aeneas's notation for a contract: the computation does not fail, and `P`
holds of what it returns. `loop.spec_decr_nat` is the rule for loops, and it asks for the two
things that every rule for loops asks for, a measure and an invariant.

Then come some fifty lines that we do not print. A tactic, `step`, goes through the body one line
at a time and looks for the contract of each operation. For `share + 1` it wants to know that the
sum fits. Where the tactic gets stuck, Lean shows you a goal, and you go on by hand. In the end
stands this:

```lean
/-- The theorem of Chapter 1, now about the Rust function. -/
theorem split_into_fair (total : U32) (shares : Slice U32)
    (some_guest : 0 < shares.length) (few : shares.length ≤ U32.max) :
    split_into total shares ⦃ out => Fair total shares.length (cents out) ⦄ := by
  apply WP.spec_mono (split_into_spec total shares some_guest few)
  rintro out same
  rw [same]
  exact split_fair total shares.length some_guest

/-- info: 'till.split_into_fair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms split_into_fair
```

`Fair` is Chapter 1's definition, and `split_fair` is Chapter 1's theorem. The file is imported,
not copied. So the argument about sums was made once, in a world of lists and natural numbers, and
holds for a Rust function that changes a slice in place. The axioms are Lean's usual three.

And the limit on the number of guests? It is there as well, as `few`. Leave it out, and after two
steps Lean shows you this:

```text
case hnz
total : U32
shares : Slice U32
some_guest : 0 < shares.length
out : U32
out_post : out = UScalar.cast UScalarTy.U32 shares.len
⊢ ↑out ≠ 0
```

We know that the length is not zero. We have to show that its lowest 32 bits are not. One look,
and you see what is wrong, not with the proof, but with the function. This is what a goal can do
for you. Verus said the same thing in its way, with an underlined division, but it did not tell
what it knew.

### What you trust, and what is missing

Lean's kernel checks the proof. What nobody checks is that `Till.lean` says what `lib.rs` does.
For that you trust Charon and Aeneas, and Aeneas's descriptions in Lean of the parts of the
standard library that you use, such as `Slice.update`. Part of the method has been proved. The
authors have shown that the way in which Aeneas steps through a program amounts to a correct
borrow checker.

The price is the proof. Ours has about eighty lines for a function of ten. It also covers less of
Rust. Aeneas works on "a subset of safe Rust", and some shapes of nested loops are among the
things that it does not do yet. `unsafe` blocks and threads are plans.

Its strength is that the source stays as it is. Microsoft has chosen it for SymCrypt, its library
for cryptography, and gives as a reason the "clean separation between code and proofs". The people
who tune the code need not read proofs. You have met another user. AnTT's second kernel, the one
of Chapter 14, is a Rust program, and the theorem about it was proved in Lean, on Aeneas's
translation. So in one corner Rattle's own trust rests on this tool.

## Side by side

| | Kani | Verus | Creusot | Aeneas | Rattle |
|---|---|---|---|---|---|
| the statement is | a harness, like a test | in the source, in a macro | in the source, in attributes | in a Lean file | in the source, as a type |
| who proves | a SAT solver | Z3, with your hints | several solvers, with your hints | you, in Lean | you or a model, in AnTT |
| loops | copied up to a bound | invariant | invariant | invariant or induction | invariant |
| a refusal shows | an input | the clause that fails | the function | the goal | the goal |
| `unsafe` code | reads it | write it with ghost permissions | write it with ghost permissions | no | separation logic |
| threads | no | yes | yes | no | yes |
| you trust | translation, solver, your bound | translation, Z3 | translation, Why3, solvers | translation, Lean's kernel | front end, AnTT's kernel |
| compiler | rustc | rustc | rustc | rustc | its own, proved |
| license | Apache 2.0 or MIT | MIT | LGPL 2.1 | Apache 2.0 | Apache 2.0 |

And the same function, in numbers:

| | Lines of statement | Lines of hints or proof | Time for a yes | Time for a no |
|---|---|---|---|---|
| Kani, 4 guests | 19 | 0 | 8 s | 6 s |
| Verus | 15 | 25 | 0.6 s | 0.6 s |
| Creusot | 17 | 17 | 10 s | 12 s |
| Aeneas | 4, and `Fair` | 77 | 6 s | 4 s |

> [!NOTE]
> Measured on 26 December 2026 in a Linux container with three processors on an Apple M4 Pro. The
> times are for the whole command, once its files are in memory. The first run takes some seconds
> more. Chapter 16 has the numbers for Rattle, measured under Rosetta and thus not comparable.

Do not read the second table as a race. The numbers belong to one small function, written by
people who had seen it before. What it shows is a pattern. The more a tool does alone, the less it
can tell you when it fails and the more you have to believe. At one end you pay with a bound, and
at the other with your time.

Rattle's column has something that no other has, and something that it lacks. The proof goes on
where the others stop, through a compiler down to the bytes, as Chapter 18 shows. For that you
give up rustc, crates.io, and every platform but one. The four tools of this chapter leave you in
the ecosystem and end at a form of the program that rustc compiles afterward, unproved.

### Which one?

**A parser of input from outside.** Kani. The bugs are panics and wrong indices, they have small
examples, and there is nothing to state beyond "it does not panic".

**An algorithm with a loop that you do not quite believe.** Verus or Creusot. You will have to
find the invariant, and finding it is the point. If your team already writes `debug_assert!`, they
have half of it.

**An `unsafe` block that you have inherited.** Kani first, as it reads the block as it is. If you
are about to write a new one, then Verus, with ghost permissions from the start.

**A protocol or a lock.** Verus has the most to offer of the four. This is work for weeks.

**Mathematics in Rust clothes**, such as cryptography or a numeric kernel. Aeneas, because the
hard part is a theorem, and the theorems are in Lean and Mathlib.

**A function that a language model rewrites every day.** Whatever you choose, let the statement
stand where the model may not change it. Chapter 20 is about this.

### Others

Four tools are not all. *Prusti* is an older relative of Creusot, on the Viper platform. *Flux*
gives Rust refinement types, `i32{v: 0 < v}`, and finds many invariants without help. It checks
less, and costs less. *hax* translates Rust to several proof assistants, among them Lean, and is
used for cryptography. *RefinedRust* is the most demanding one. It proves `unsafe` code in Rocq,
down to a model of Rust itself, and Rattle's authors name it as the source of their ghost names
for `&mut`. *Gillian-Rust* combines two worlds, with automation for the safe part and separation
logic for the unsafe one.

## Common confusions

**"Kani is a fuzzer."** A fuzzer tries inputs and hopes. Kani covers all of them up to the bound,
and when it says `SUCCESSFUL`, there is no counterexample below that.

**"Verified means verified for every input."** It means for every input that the contract admits.
Our `requires` excludes the empty table and a slice of 16 GiB. What happens there is up to the
caller, and rustc does not check that they have read it.

**"The solver could not prove it, so the code is wrong."** Verus and Creusot refuse a correct
function without the right invariant in the same words as a wrong one. Only Kani hands you an
input.

**"The borrow checker is a separate matter."** All four stand on it. Without the promise that a
`&mut` is alone, there would be no pair of values, no pure function and no `^x`.

**"Aeneas proves Rust programs."** It translates them. You prove, and Lean checks. What the
theorem is worth depends on the translation.

**"A prophecy predicts the future."** It names a value that will be known later. Nothing is
computed from it before that time, and rules see to it.

## Summary

- Four tools verify ordinary Rust. All of them let rustc check types and borrows first, and build
  on the promise that nobody else sees what a `&mut` points to.
- Kani needs no proof. It covers every input up to a bound and answers with a counterexample or
  with none. The bound in the harness is your responsibility.
- Verus and Creusot want contracts and invariants beside the code and give them to solvers. They
  hold for every size, and a refusal says little about its reason.
- A `&mut` can be described by its value now and its value at the end. Creusot and Verus name the
  second one before it is known. Aeneas makes a function of it.
- Aeneas turns a Rust function into one in Lean. Chapter 1's theorem now holds for a Rust function
  that works in place, with Lean's kernel as the judge and the translation as the thing to trust.
- `shares.len() as u32` was wrong for a slice of $2^{32}$ places. The bounded check could not see
  it. The other three demanded a limit, and the limit now stands in the contract.
- What Rattle adds is a proof that goes on through the compiler. What it asks for is that you
  leave the ecosystem.

## Exercises

1. Let the *last* guests pay the extra cent. The condition becomes `(i as u32) < guests - extra`,
   and the two branches change places. Which of the four statements still hold? Which of the
   proofs have to be changed? Try it with Kani and with Verus.
   *Hint:* `Fair` says nothing about who pays. Then look at the two lines of Verus's invariant
   that speak of `extra`, and at `split_into_spec` in Lean.
2. Get rid of the `requires` in Verus. Let `split_into` return a `bool`, and `false` if there is
   nobody or if there are too many. Write a contract that says exactly when it returns `true`, and
   what the slice holds if it does not.
   *Hint:* two early conditions in the body are enough. The proof of the loop does not change.
3. `naive_into` is not fair, but it does promise something. State in Verus how much it can lose at
   most, and prove it.
   *Hint:* `sum <= total < sum + guests`. You need one more nonlinear fact before the loop, and
   one after it for the order of the factors.
4. Set `MOST` to 2, 4, 6 and 8 and write down Kani's times. Then remove the assertion about the
   sum. What does this tell you about where the time goes, and about what to put in one harness?
   *Hint:* `unwind` has to grow along. Without the sum, try 16 as well.
5. The translated function fails for an empty slice. Prove in Lean that `split_into total shares`
   equals `fail .divisionByZero` if `shares.length = 0`. Why can you not state this in the
   notation `⦃ … ⦄`?
   *Hint:* show first that the converted length is `0#u32`, then unfold the division.
6. Choose a function from a crate of yours, one with an index in it. Write the Kani harness. Then
   write down, without proving anything, what you would put into `requires` and `ensures`. Which
   of the two was harder, and what did you find out about the function?
   *Hint:* start with "it does not panic". For this the body of the harness is a single call.
