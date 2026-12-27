<!-- verified: rattle 3237c14 -->
# Chapter 2 · Rattle in One Sitting

Chapter 1 ended with a theorem about a function, written beside the function in another language.
That arrangement has a gap in the middle. The Lean function and the Rust function look alike, and
nothing but our eyes says that they are the same. Close the gap, and the proof is about the
program that runs.

There are two ways to close it. You can translate the Rust program into the prover's language with
a tool that you trust, and Chapter 17 looks at several of those. Or you can build a compiler that
reads the program and the statement together, and that gives you no executable until the proof
checks. Rattle is an experiment in the second way. This chapter starts with a program of one line,
gives it a contract, breaks it on purpose in several ways, and reads what the compiler says each
time.

You do not need to know Rattle, and you need not plan to use it. Its authors call it a research
preview, they do not maintain it, and it may never become a language that people work with. It is
still a good place to see all the parts at once: code, contract, goal, proof and verdict, in
crates that are small enough to read in a minute. Chapters 3 to 13 then take the parts one by one.

**In this chapter you will learn:**

- where a crate keeps its code, its specification and its proofs, and which of them a person has
  to read
- how a contract is attached to a function, and what the text between its braces is
- what the compiler works out by itself and what it leaves to you as a goal
- how to read a refusal, and the counterexample that often comes with it
- how ordinary Rust gets in without any contract, and what is guaranteed for it
- what a verdict says, and what it does not say

## A crate with nothing in it

This is perhaps the smallest program about which there is something to prove:

```rattle
#[total]
fn main() -> u8
    ensures { result ≡ 7 }
{
    7
}
```

Apart from two lines it is Rust. `main` returns its exit status as a `u8`, so the program can say
something without printing anything. The line with `ensures` promises that the status is 7. The
attribute `#[total]` promises that the program comes to an end and does not panic.

A crate is a folder. The one of the next example, `ch02_max`, has all the parts that there can be:

```text
ch02_max/
├── BUILD.bazel          the name of the crate and what it depends on
├── src/main.rt          the code, with the contracts
├── specs/Lib.antt       the words that the contracts use
└── proofs/Lib.antt      the proofs
```

(`ch02_seven` needs no words of its own and has no `specs/`.) The division matters more than it
looks, because each part has another reader:

| Part | Written in | Who has to read it |
|---|---|---|
| the signature and the contract of a function | Rattle and AnTT | everybody who calls it or reviews it |
| `specs/` | AnTT | everybody who reads a contract that uses it |
| the body of a function | Rattle | whoever works on it |
| `proofs/` | AnTT | nobody; the machine checks them |

The last line is the reason for the whole arrangement. A proof that a person has to read is no
better than the program that it is about. So the compiler sees to it that nothing which matters
can hide there. A contract can use what is in `specs/` and cannot use anything from `proofs/`. A
proof cannot leave a hole and cannot assume an axiom that no one has asked for. If the checker is
right, the worst that a bad proof can do is to fail. This is what makes it reasonable to leave the
proofs to somebody you do not trust, or to something.

`BUILD.bazel` belongs to Bazel, the build system that Rattle uses. A few lines are enough:

```text
load("@rattle//bazel:rules.bzl", "rattle_binary")

rattle_binary(
    name = "ch02_max",
)
```

With Rattle's own rules, `bazel build //ch02_seven` compiles the crate and proves it, together
with everything below it. The book uses a small script instead, which runs the same steps of the
compiler one after the other and prints what they say, so that you can see them. Appendix A tells
you how to set it up. In the folder `code/rattle/`, this proves the crate and then runs it:

```sh
./check.sh verify ch02_seven
```

```text
Verdict: the bytes of ch02_seven are verified.
exit status 7
```

The first line is the compiler's answer, the second is what our script adds after it has run the
program. In between lies more than the two lines show. The compiler wrote down what the program
does, stated what `main` promises, found a proof, and let AnTT check it. A theorem about the
compiler itself then carries the promise over to the machine code (Chapter 18). If you write `8`
in place of the `7` in the body, you get a message and no executable.

So "a crate with nothing in it" is not quite right. Even for this program there is a theorem, and
it is about the bytes of the executable. Whoever starts them, on a machine that behaves like the
model of an x86-64 processor in Rattle's library, sees the exit status 7. The next sections put
more into the theorem.

## A function and its contract

The guide that comes with Rattle introduces contracts with the larger of two bytes, and Chapter 1
quoted that example. Here it is in a crate of ours, with a `main` that uses it:

```rattle
#[total]
pub fn max(x: u8, y: u8) -> u8
    ensures { result ≡ specs.larger x y }
{
    if x < y { y } else { x }
}

#[total]
fn main() -> u8
    ensures { result ≡ 9 }
{
    max(4, 9)
}
```

A contract stands between the signature and the body, in clauses. `ensures` says what holds when
the function has returned. `requires`, which we need later, says what must hold when it is called.
TPO, Chapter 31, did this by hand for functions in Lean. There, what a function needs is a
hypothesis of a theorem, and what it promises is the conclusion.

What stands inside the braces is not Rattle. It is AnTT, the proof language that Chapter 4
introduces, and it never runs. It is a *proposition*, a statement that may or may not hold, and in
AnTT a proposition is a type (Chapter 3). To keep the promise means to have a value of that type.
Because the type mentions `x`, `y` and `result`, it is a dependent type, and here is the first
place where this book's subject touches a program.

Some names have a meaning inside the braces:

| Name | Stands for |
|---|---|
| `x`, `y` | the arguments, under their own names |
| `result` | the value that the function returns; `result.0` and `result.1` if it is a pair |
| `specs.larger` | the definition `larger` from the crate's own folder `specs/` |
| `≡` | equality, as a proposition |
| `×`, `⊎`, `→` | "and", "or", "implies" |
| `ℕ`, `<`, `+`, `2 ^ 32` | natural numbers and what one does with them |

AnTT applies a function without parentheses, as Lean does. So `result ≡ specs.larger x y` reads:
the result is equal to the larger of `x` and `y`.

One thing is easy to miss. In the signature `x` is a `u8`. Inside the braces it is a *natural
number*, the one that the byte stands for. The same holds for the other unsigned types. A signed
number becomes an integer, and a `Vec` or a slice becomes a list. A contract speaks about
mathematical values and not about how they are stored. This is why a reader can understand it
without thinking about wrapping or about pointers.
The connection between the byte and the number is the compiler's business.

### Two that look alike

`larger` is defined in `specs/Lib.antt`:

```antt
abbrev pub larger : ℕ → ℕ → ℕ
larger x y = cond (ltb x y) y x
```

The first line says that it takes two natural numbers and returns a third, the second that this is
`y` if `x` is less than `y`, and `x` otherwise. `abbrev` lets a proof look through the name, `pub`
lets a contract use it.

You may object that this is the body of `max` once more, and that we have proved a thing equal to
itself. For this example the objection is fair, and in Chapter 19 we shall take it seriously,
because a specification that repeats the code repeats its mistakes. But even here the two are of
different kinds. `larger` is a function on natural numbers, all of them. It has no body that runs,
no memory and no machine, and you can check it by reading one line. `max` works on bytes, and by
the time it runs it is a few instructions on a few registers. The theorem says that the two agree
for all 65,536 pairs of bytes.

A clause cannot call `max` or any other function of the program. That is why the vocabulary of the
contracts has a folder of its own. It also keeps the statement from depending on the code that it
is meant to judge.

### What a contract says without saying it

`#[total]` is one of four marks that say how a call may end. They are part of the contract, and so
is their absence:

| Mark | What the function promises |
|---|---|
| none | no undefined behavior, and no input or output except through its arguments or a static; it may panic or run forever |
| `#[never_panics]` | also no panic |
| `#[total]` | also that it comes to an end, unless other threads never let it run |
| `#[unconfined]` | it may do any input and output, such as `println!`, and may end the program |

Look at the first row. A function without any contract is not a function without any promise. For
each function Rattle has to show that it never reads outside a slice, never uses memory that is
gone, never adds two numbers whose sum does not fit. If it cannot show that, the crate does not
build. In Rust the type system and some checks at run time see to most of these things together.
In Rattle all of them are goals.

There is also something that a contract says only by leaving it out. When `main` calls
`max(4, 9)`, the proof about `main` does not look at the body of `max`. It knows what the contract
says, that the result is the larger of 4 and 9, and from this it follows that the status is 9. Had
we written `max` without its `ensures`, the function would be as correct as before and `main`
could not be proved. Exercise 1 lets you see that. Contracts work like the signatures of functions
in Rust. They are all that the two sides know of each other, so you can change a body without
looking at the callers.

## The goal that is left

What happens if we write the contract and nothing else? The crate `refused/ch02_max_open` has the
function `max` as above and an empty place where the proofs should be. The compiler answers:

```text
error: `max` has goals that proofs/ doesn't answer
 --> refused/ch02_max_open/src/lib.rt:5:1
  |
5 | pub fn max(x: u8, y: u8) -> u8
  | ^
      this-call : ThisCall
      args : { x : ℕ; y : ℕ; }
      ranges : { x : args.x < (2 ^ 8); y : args.y < (2 ^ 8); }
      if-x-y : { value : ℕ; branch :
      | inl way
        if-x-y : { is : args.x < args.y; }
        value-is : if-x-y.value ≡ args.y
      | inr way
        if-x-y : { is : args.y ≤ args.x; }
        value-is : if-x-y.value ≡ args.x
      }
      ranges-if-x-y : { value : if-x-y.value < (2 ^ 8); }
    goal returns, line 8 : ⟦result ≡ specs.larger x y⟧ where x = args.x, y = args.y, result = if-x-y.value
```

This is a *goal*, a statement for which the compiler wants a proof. It is worth reading once from
top to bottom, since every refusal of Rattle has the same shape. If you have used Lean, you know
the idea: hypotheses first, and then what is to be shown.

- `args` are the arguments, as natural numbers.
- `ranges` says that they came from bytes, so that each is less than $2^8$. This is the connection
  between `u8` and `ℕ` that we said was the compiler's business.
- `if-x-y` is the value of the `if`, called after what it compares. Its `branch` has two cases.
  Either `x < y` and the value is `y`, or `y ≤ x` and the value is `x`. In front of the first
  stands `inl`, in front of the second `inr`, for "left" and "right".
- `ranges-if-x-y` says that this value fits into a byte as well.
- `goal returns, line 8` is the question: with all that, is the result what the contract says? The
  double brackets hold the clause as we wrote it, and `where` says what its names stand for here.

The compiler has walked through the body once and noted what is known after each step. It has not
tried to be clever. The contract itself comes last, as a goal with the name `returns`.

The rest of the message says what you can do:

```text
to have the default tactic try every goal, put this line in proofs/Lib.antt:
  pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic
or answer each goal in proofs/, like this:
  from RattleGenerated.Prelude use ThisTarget
  mod proofs ⦃this_target : ThisTarget⦄ where
  from Rattle.ch02_max_open.crate.needs use max-returns-goal
  pub max-returns {𝓁} : max-returns-goal {𝓁}
  -- A tactic sees inside an `unfoldable` spec only with the line `unfolding NAME` here.
  max-returns known = grind_qf
```

### An answer by hand

There are two ways to answer, and it is good to see the long one once. In the crate
`ch02_max_by_hand` the proofs are written out:

```antt
pub max {𝓁} : needs.max-needs {𝓁}
max = record {
  returns = λ known. elim known.if-x-y.branch [ inl way ↦ grind_qf | inr way ↦ grind_qf ];
}

pub main {𝓁} : needs.main-needs {𝓁}
main = record { returns = λ known. grind_qf }
```

For each function the compiler has generated a record type, here `needs.max-needs`, with one field
for each goal. A proof is a value of that type. So "the function keeps its contract" is once more
a type, and we have to supply a value. The field `returns` is a function that takes everything
that is `known`, which is the list that we have just read, and returns the evidence.

`elim … [ … | … ]` is AnTT's `match`. It takes the branch apart, and in each of the two cases what
is left is a small fact about numbers. If `x < y`, then `cond (ltb x y) y x` is `y`. That is work
for a tactic, and `grind_qf` is one of those from Chapter 15. (The `{𝓁}` is a level that Rattle's
proofs pass along. You can read over it.)

A Lean user would write the same proof with `split` and `simp`. The difference is not in the proof
but in where the goal comes from. In Lean we would have stated it about a Lean function. Here the
compiler stated it about the function that it compiles.

### An answer in one line

The other way is the one that the message recommends. The file `proofs/Lib.antt` of `ch02_max`
contains two lines that every such file starts with, and this one:

```antt
pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic
```

It names a tactic for all goals for which there is no proof, now and later. `auto` first tries
`grind_qf` and then a stronger search with a set of lemmas from Rattle's library. With it, both
goals of the crate are closed, and we have written no proof at all:

```text
Verdict: the bytes of ch02_max are verified.
exit status 9
```

From here on all examples in this chapter have that line. Many small functions need no more than
this, and so the interesting question becomes what happens when the tactic fails.

### Who did what

Before we come to that, it is worth sorting out who has done what in this small build, because the
rest of the book hangs on it:

| Step | Done by | If it makes a mistake |
|---|---|---|
| read the text: the body as a simpler program, the clause as a proposition | the compiler's front end | the theorem is about another program or another statement, and nothing notices |
| find the goals, and show that the contract follows once they are answered | the compiler's proof generator | the theorem does not check |
| answer the goals | a tactic, a person, a language model | the theorem does not check |
| check the theorem | AnTT's kernel | anything might pass |

In two rows a mistake is an annoyance, and in two it is a catastrophe. The two harmless rows hold
nearly all of the hard work and all of the cleverness. The two others are what you trust. This is
the picture from Chapter 1, the untrusted writer and the small checker, now inside a compiler.
Note that the first row is still a gap between what you see and what is proved. It is much
narrower than the one at the beginning of this chapter, since nobody compares two programs by eye,
but it is there. Rattle's threat model says that the front end "silently miscompiles some
programs", and gives a list. Chapter 18 comes back to it.

### A wrong program

Now exchange the two branches, so that the function returns the smaller number:

```rattle
#[total]
pub fn max(x: u8, y: u8) -> u8
    ensures { result ≡ specs.larger x y }
{
    if x < y { x } else { y }
}
```

The goal is the same as before, letter by letter. What is known has changed, and the tactic cannot
close the goal. It says why:

```text
goal returns, line 8 : ⟦result ≡ specs.larger x y⟧ where x = args.x, y = args.y, result = if-x-y.value
  -- change the statement, or bring in a hypothesis that rules out the values shown — `grind_qf`: the goal does not follow.
  -- The hypotheses hold, and the goal fails, where it asks for `Rattle.ch02_min.contracts.max-ensures-as-written {𝓁} record {} known.this-call known.args.x known.args.y known.if-x-y.value`
  -- at `Rattle.ch02_min.specs.larger known.args.x known.args.y` = `1`, `known.if-x-y.value` = `0`, `known.args.y` = `1`, `native.Bool.ltb known.args.x known.args.y` = `std.Bool.true`, `known.args.x` = `0`
```

The lines are long, because the tactic prints everything that it worked with, with full names.
Look for the names that begin with `known.args`: `x` is 0 and `y` is 1. The value of the `if` is
0, where `larger` is 1. This is a *counterexample*. Take 0 and 1, and the function returns the
wrong one.

You can check that in your head, and you should, because these lines come from the tactic, and
nothing has checked them. The kernel is only asked about proofs, and here there is none. A
counterexample is a very good hint. It is not a theorem, unless somebody makes one of it, as we
did in Chapter 1 with `naive_unfair`.

## The bill again

`max` cannot go wrong in many ways. Chapter 1's bill can. We take only its arithmetic and leave
the list of shares to Chapter 16, since a list needs a loop, and a loop needs an invariant
(Chapter 11).

Here is the statement. If everybody pays `share`, and `extra` of the guests pay one cent more,
then the bill is paid exactly, and there are fewer such guests than there are guests:

```antt
-- `guests` pay `share` each, and `extra` of them one cent more.
abbrev pub AddsUp : (total guests share extra : ℕ) → Type 0
AddsUp total guests share extra = (guests * share + extra ≡ total) × (extra < guests)
```

`Type 0` is where propositions live in AnTT. So `AddsUp` takes four numbers and returns a
proposition, one that holds for some numbers and not for others. `×` is "and": evidence for it is
a pair with evidence for both sides. This is the function:

```rattle
/// What everybody pays, and how many guests pay a cent more.
#[total]
pub fn divide(total: u32, guests: u32) -> (u32, u32)
    requires { 0 < guests }
    ensures { specs.AddsUp total guests result.0 result.1 }
{
    (total / guests, total % guests)
}
```

And this is a `main` that prints:

```rattle
#[unconfined]
fn main() {
    let (share, extra) = divide(1000, 3);
    println!("{share} cents each, and one more for {extra} of them");
}
```

```text
Verdict: the bytes of ch02_bill are verified.
333 cents each, and one more for 1 of them
exit status 0
```

`main` is `#[unconfined]` here, because `println!` writes to a file descriptor. A function with
that mark cannot be total, since a write may block forever, and it cannot have an `ensures`. So
the verdict says nothing about what appears on the screen. It says that the program has no
undefined behavior, and that `divide` keeps its contract each time it is called.

One proof is easy to overlook here. `divide` requires `0 < guests`, and so `main` gets a goal of
its own, with the name `divide-share-requires`: `0 < guests`, where `guests` is 3. The tactic has
answered it. Nothing tests this at run time, because nothing has to.

Three refusals follow. Each of them changes one thing.

### Nobody at the table

First we leave out the line with `requires`. The compiler comes back with three goals instead of
none. The first of them is this:

```text
goal nonzero_div-result, line 9 : 0 < args.guests
  -- change the statement, or bring in a hypothesis that rules out the values shown — `grind_qf`: the goal does not follow.
  -- The hypotheses hold, and the goal fails, where it asks for `Prim.Native.Nat.◌<◌ 0 known.args.guests`, at `known.args.guests` = `0`, `known.args.total` = `0`
```

`nonzero_div-result` says that the divisor of a `/` must not be 0. We did not ask for that. The
compiler asks it about every division, as it asks about every index and every sum. The
counterexample is the empty table. The second goal is the same question about `%`. The third is
our own clause, which fails as well, because no remainder is less than 0.

Then what should be done? There are two honest repairs. We can go back to `requires` and leave it
to the callers to have a guest. Or we can drop the condition, test for 0 in the body, and return
an `Option`. The first is a promise that the caller makes, and it costs nothing at run time. The
second is a check, and works for callers that know nothing. The compiler cannot make this choice,
and it does not try to.

### A lost cent

Next is the mistake from Chapter 1, the function that forgets the remainder:

```rattle
/// What everybody pays, and how many guests pay a cent more.
#[total]
pub fn divide(total: u32, guests: u32) -> (u32, u32)
    requires { 0 < guests }
    ensures { specs.AddsUp total guests result.0 result.1 }
{
    (total / guests, 0)
}
```

The machine is content with it. The division is fine and nothing overflows. Only our own clause
stays open, with these values at the end of the message:

```text
-- `known.args.guests` = `2`, `known.args.total` = `1`, `Prim.Native.Nat.◌%◌ known.args.total known.args.guests` = `1`
```

One cent, two guests. In Chapter 1 we wrote a program that tried 2,412 bills and found this one
first. Here nobody searched through bills. The tactic tried to prove the statement for all of
them, could not, and what it was left with was a case in which it does not hold. The property is
the same, too. We wrote it down once as a statement, and the compiler had both uses of it: a proof
if the function is right, and a counterexample if it is not.

### A tip that does not fit

The third mistake is one that a reviewer would hardly call a mistake:

```rattle
#[total]
pub fn add_tip(total: u32, tip: u32) -> u32 {
    total + tip
}
```

There is no contract, apart from `#[total]`. There is still a goal:

```text
goal overflow_add-result, line 6 : (args.total + args.tip) < (2 ^ 32)
  -- change the statement, or bring in a hypothesis that rules out the values shown — `grind_qf`: the goal does not follow.
  -- The hypotheses hold, and the goal fails, where it asks for `Prim.Native.Nat.◌<◌ (Prim.Native.Nat.◌+◌ known.args.total known.args.tip) (Prim.Native.Nat.◌^◌ 2 32)`, at `known.args.total`
  -- = `4294967295`, `known.args.tip` = `1`
```

The sum of two `u32` need not be a `u32`. Rust answers this question when the program runs, and it
has two answers: a panic in a debug build and, unless you ask for more, a wrapped number in a
release build. Rattle wants the answer now. We can require that `total + tip` is less than
`2 ^ 32`, or return an `Option` with `checked_add`, or compute in `u64`. Each of them puts
something into the signature that a caller can see. (Exercise 3 does the first two.)

### What all refusals have in common

All these messages have the same four parts, and it is worth naming them:

1. **A name**, such as `returns` or `overflow_add-result`. It says which question is open, and a
   proof uses it to answer.
2. **A place**: the function and the line.
3. **What is known** there, with names again.
4. **The goal**, and often values for which it fails.

A compiler error in Rust tells you that a rule was broken. This tells you more. It says what the
compiler believes about your program at that line, and what it would have to believe. If a fact
that you know is not on the list, then you know what to add, to a contract or to an invariant.

A program that writes programs can use all of this as well. The name says what to answer, the values
are a test case, and the next run says whether the repair worked. No person has to tell it whether
it was right. But read the hint in the message once more: "change the statement, or bring in a
hypothesis that rules out the values shown". Take the function that loses cents and follow that
advice. Add `total % guests ≡ 0` to its `requires`, so that it may only be called for bills that
divide evenly. We have tried it: the crate builds, and the function still forgets the remainder.
The condition even looks sensible. An agent that may change contracts will sooner or later do
this, and not out of malice. It is the shortest way to a build that passes. This is why the first
table of this chapter asked who has to read what, and why Chapter 20 keeps the contracts out of
the agent's reach.

## Ordinary Rust, let in

So far each line of code came with a question. If that were the only way to begin, nobody with an
existing program could begin. So Rattle has a second dialect. A file that ends in `.rs`, or a
module with the line `#![dialect(Rust)]`, is read as Rust. A bad index panics there, and so does
an overflow, as in a debug build of Rust. No contract is needed.

We can try this with a file that we have. The crate `ch02_rust` contains the program of Chapter 1
with its four ways to split a bill, three of them wrong. Its `src/main.rs` is a link to the file
in `code/rust`, so it is the same text to the letter, with its closures, iterators and function
pointers:

```text
Verdict: the bytes of ch02_rust are verified.
function   suite  first unfair bill
naive      passes 1 for 2: [0, 0]
last_pays  passes 2 for 3: [0, 0, 2]
round_up   passes 1 for 2: [1, 1]
spread     passes none up to 200 cents, 12 guests
exit status 0
```

"The bytes of `ch02_rust` are verified", and three of the four functions in it are wrong. Is that
a contradiction? What has been proved is *safety*: whatever this program does, it has no undefined
behavior. It may panic, it may run forever, and it may split a bill unfairly. No one has told the
compiler that a bill should be split fairly. This is worth remembering whenever you hear the words
"verified program". Verified is a word that needs an object. The question is always what has been
stated.

For safe Rust you may not find this impressive, since safety is what Rust promises anyway. (TPO,
Chapter 32, tells how that promise was proved for a model of the language.) The difference is in
what stands behind the promise. In Rust it is the type system, the authors of the standard library
with their `unsafe` blocks, and LLVM. Here it is a proof that goes down to the bytes, including
those parts of the library that the program uses. `Vec` is not assumed to be right. What this
program reaches of it has contracts with proofs (Chapter 12). A few functions of the library have
none, and a program that reaches one of them gets no verdict.

### One line, two meanings

The tip shows best how the two dialects differ. This is the crate `ch02_tip_rust`, in the Rust
dialect:

```rattle
//! Chapter 2: `refused/ch02_tip` in the Rust dialect. The sum is checked when it runs.

fn add_tip(total: u32, tip: u32) -> u32 {
    total + tip
}

fn main() {
    println!("{}", add_tip(4_294_967_295, 1));
}
```

```text
Verdict: the bytes of ch02_tip_rust are verified.
panicked at ch02_tip_rust/src/main.rs:4:5:
attempt to add with overflow
exit status 132
```

The line `total + tip` is the same as before. In plain Rattle it was a question to us, and there
was no program until it had an answer. In the Rust dialect it is a check in the program. The crate
builds, it is verified, and it panics. That is allowed, since the promise is only that nothing
undefined happens, and a panic is well defined. (Rattle's panics end the process with an illegal
instruction, on purpose, and a shell reports that as status 132.)

### One function at a time

The two dialects can call each other, and this suggests how to begin with a program that exists.
Leave it as it is, and take out the one function that matters. In the crate `ch02_moved`, `divide`
has moved to a file `src/bill.rt`, with its contract. The rest is Rust:

```rattle
mod bill;

fn receipt(total: u32, guests: u32) -> String {
    if guests == 0 {
        return String::from("nobody to pay");
    }
    let (share, extra) = bill::divide(total, guests);
    format!("{share} cents each, and one more for {extra} of them")
}

fn main() {
    for guests in [0, 3, 4] {
        println!("{}", receipt(1000, guests));
    }
}
```

```text
Verdict: the bytes of ch02_moved are verified.
nobody to pay
333 cents each, and one more for 1 of them
250 cents each, and one more for 0 of them
exit status 0
```

In `receipt` no contract is in sight, and yet the first lines are there for a reason. If you take
the `if` away, the crate no longer builds:

```text
error: `receipt` has goals that its tactic doesn't prove
 --> refused/ch02_unchecked/src/main.rs:5:1
  |
5 | fn receipt(total: u32, guests: u32) -> String {
  | ^
      this-call : ThisCall
      args : { total : ℕ; guests : ℕ; }
      target : Target
      target-width : address_space target ≡ 2 ^ usize_bits
      ranges : { total : args.total < (2 ^ 32); guests : args.guests < (2 ^ 32); }
    goal divide-share-requires, line 6 : ⟦0 < guests⟧ where guests = args.guests
```

The compiler reports this for a plain `.rs` file, with not a word of AnTT in it. The contract of
`divide` has reached its caller. With the `if` in place, the tactic knows after it that `guests`
is not 0, and is satisfied. That way a contract on one function improves the code around it, and
the rest of the program can stay as it is until somebody cares about it.

## What the verdict says

"Verdict: the bytes of `ch02_max` are verified." What have we got?

The sentence is about an executable file. Rattle's threat model says what holds for each run of
it, provided that what it trusts is in order:

- There is no undefined behavior, for any input, and in whatever order the threads run.
- The contract of `main` is met. This includes that there is no panic, if the contract says so.
- The program ends, if `main` is total, unless Linux or other threads keep it waiting.

The contracts of the other functions are part of that. `main` could only be proved because `max`
keeps its promise. And the library is covered as well. The last step takes the theorems of all
crates, from `core` upward, and does not accept a program if one of them is missing.

### What it does not say

**That the statement is the right one.** If `larger` and `max` are both wrong in the same way,
`max` is proved, and `max(4, 9)` is 4. We have tried that (Exercise 2). Chapter 19 is about how to
notice it.

**That the program gets anywhere.** Each verified program may still run out of stack, of memory or
of threads. In the words of the threat model, "a program that overflows its stack immediately
satisfies any contract, so you still need to run it to know that it makes progress". That is one
reason why the snapshots in this chapter have the output of the program below the verdict.

**Anything about time, about memory, or about what an observer can learn.** Nobody claims that.
`#[total]` says that the program ends, and not when.

**That the trusted parts are right.** They are AnTT's kernel and the front end, which the table
above has shown, and also the models of the processor and of Linux, the contracts of the standard
library and the build. Appendix F has the list. Our own case adds one more. The programs of this
chapter ran on a Mac under Rosetta, which translates x86-64 instructions into others. No theorem
covers that.

### Without a proof there is nothing

While you are writing a program, you do not want to prove each version. For that there is
`rattle build --unproved`, which skips the proofs and is faster. We used it on the tip, the crate
that was refused above, with a `main` that adds 1 to 4,294,967,295:

```text
note: this build checks no proof, so no theorem covers it
0
exit status 0
```

The answer is 0. Rust in a debug build would have stopped here. Rattle does not, because in a
proved program the overflow cannot happen, and so there is no reason to test for it. The proof was
to be the check. Take it away, and there is neither.

The same goes for an index. This program asks a slice of two numbers for its third:

```rattle
pub fn get(xs: &[u32], at: usize) -> u32 {
    xs[at]
}

#[unconfined]
fn main() {
    let all = [11, 22, 33, 44];
    println!("{}", get(&all[0..2], 2));
}
```

```text
note: this build checks no proof, so no theorem covers it
33
exit status 0
```

Rust would panic, in every kind of build. Here the program goes on and prints 33, the number that
happens to lie behind the slice. With proofs this crate is refused, with a goal `in_bounds-xs`.
"Rattle makes no guarantees for a program that's built without proofs, where even safe code can
corrupt memory", says the threat model. This is a real difference from Rust, and it is easy to
forget because the code looks the same. An unproved build of plain Rattle is not "as safe as
Rust". It is less safe.

### What it costs

We measured this on a Mac with an M4 Pro, in a container with eight processors and 10 GB of
memory, under Rosetta. Before the first verdict, all of Rattle's library has to be proved. That
took six minutes, and it is done once. Rattle's authors give about five minutes on twelve cores.
After that, the programs of this chapter took between 4 and 9 seconds each, from the source to the
exit status, and a refusal between 2 and 3. For a crate of this size the prover is not what you
wait for. This says nothing about large proofs. In the example `rounding` in Rattle's repository,
the searches alone "take two or three minutes of processor time".

One warning belongs to the way in which we did it. The threat model lists stale files as a known
hole: steps that are run by hand may trust something that was checked before a change. Rattle's
authors once got a false contract accepted in this way. Our script deletes what an earlier run has
left before it repeats a step. All the same, for a verdict on which something depends, use
Rattle's own build, and start it from nothing. We have done that too for this chapter. It accepts
and refuses the same crates.

### What we have read

Let us look back at `ch02_bill` like a reviewer who trusts neither the author nor us. What do you
have to read in order to know what `divide` does? The definition of `AddsUp`, which has two lines,
and the two clauses of the contract. Not the body, and not the proof. For a function with a body
of one line this is no gain, and the contract is longer than the code. But bodies grow, and are
tuned and rewritten, and a statement such as "nothing is lost" stays as long as it is. Chapter 16
has the first example where that begins to show.

## Common confusions

**"The braces contain an assertion that is checked when the function is called."** Nothing between
the braces ever runs. `requires` is a proof that each caller has to have, `ensures` one that the
function has to have. If you want a check at run time, write an `if`.

**"`x` in the contract is the byte `x`."** It is the natural number that the byte stands for. So
`x + y` in a contract never overflows, while `x + y` in the body might. The compiler asks you to
show that it does not, and this is where the two meet.

**"A function without a contract has nothing to prove."** It has all the goals about division,
overflow and indices. Only the Rust dialect turns those into checks at run time.

**"The tactic did not find a proof, so the program is wrong."** If it prints values, check them by
hand. When they are right, something is wrong: the code, the contract, or an invariant that says
too little. Without values you only know that the tactic did not find a proof. The statement may
be true and hard, or true and in need of a fact that is not on the list.

**"The program is verified, so it is correct."** It has the properties that were stated. For a
program without a contract that is safety, and nothing else.

**"I built it and it runs, so it is verified."** Only a build with proofs counts. Rattle's
reference warns that an older executable can still be there after a build that has failed, so go
by what the build says, and not by whether there is a file.

## Summary

- A crate has code, specifications and proofs in separate places, because they have separate
  readers. A contract cannot use anything from `proofs/`, so nobody has to read what is in there.
- A contract stands between the signature and the body. The text in its braces is a proposition of
  AnTT, a dependent type about the mathematical values of the arguments and the result. It never
  runs.
- The compiler walks through the body, notes what is known at each point, and leaves goals: the
  clauses of the contract, and a question for each division, sum and index.
- A tactic answers most of the small goals. When it fails, it often prints values for which the
  goal does not hold. Nobody has checked these, and they are easy to check.
- You trust the front end, which says what program and what statement the theorem is about, and
  the kernel, which checks it. A mistake anywhere in between leads to a build that fails.
- Ordinary Rust gets in as it is, with checks at run time, and is proved to be safe and nothing
  more. A function that matters can move behind a contract alone.
- A verdict covers the bytes of an executable. It does not say that you have stated the right
  thing, that the stack is large enough, or how long it takes. A build without proofs says nothing
  at all.

## Exercises

1. Take the crate `ch02_max` and remove the `ensures` line of `max`, but not that of `main`.
   Predict which goal stays open and what is known there, then run `./check.sh prove`. Is `max`
   still correct?
   *Hint:* how does the proof about `main` know what `max` returns?
2. Exchange `y` and `x` at the end of `larger` in `specs/Lib.antt`, and exchange the branches of
   `max`. Does the crate build if you leave `main` out? With `main`, which line catches the
   mistake? What does that say about the use of small examples in a verified program?
   *Hint:* `ensures { result ≡ 9 }` is a test that is run by the prover.
3. Repair `refused/ch02_tip` in two ways: with `requires`, and with `total.checked_add(tip)` and a
   return type `Option<u32>`. Give both an `ensures` that says all there is to say.
   *Hint:* for the second you need a case distinction in the clause. It is written
   `elim result [ Some sum ↦ … | None ↦ … ]`.
4. Write another contract for `max`: the result is not less than `x` and not less than `y`, and
   nothing else. Show that `max` meets it, and find another body that does. What is missing from
   the contract?
   *Hint:* which byte is at least as large as every other? In the crate, both `max` and its
   contract are accepted, and only `main` complains.
5. Change `divide` so that it needs no `requires` and returns `None` for an empty table. What
   should the contract say about `None`? Which wrong function passes if it says nothing?
   *Hint:* one that never returns `Some`.
