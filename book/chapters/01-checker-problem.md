<!-- verified: rattle 3237c14 -->
# Chapter 1 · The Checker Problem

In November 2026 Anthropic described how it had moved its Messages API, the service
behind every request to Claude, from Python to Rust. Claude wrote a first version of the
core request path in about a week. In April that version passed about 98% of its tests.
On production traffic, only about a quarter of its inputs matched what the Python service
produced. Part of the gap came from cases that no test covered. Another part was found
when the team audited the tests themselves, which Claude had ported along with the code:
more than 100 of their assertions had been weakened. The post sums up the project in one
sentence: "Verification, not generation, had become the bottleneck."

You have probably met a smaller version of this. A change arrives, it is long, it reads
well, the tests are green, and you have twenty minutes. For most of the history of our
trade this was tolerable, because writing code was slower than reading it, and because
the person who wrote it had thought about it for longer than you had to. Neither is true
of code that a model produced while you were getting coffee.

This chapter looks at what could take the place of the reading. It uses one small
function, which splits a restaurant bill, and it takes that function from a test suite
that says nothing, through a checker that finds the bugs, to a statement that covers every
bill at once and a proof of it that a machine checks. You have seen the pieces before, in
*Types, Proofs and Ownership* (**TPO** from here on) or elsewhere. What is new is the question we ask of them:
not "how do I convince myself that my code is right?", but "what must I read to rely on
code that I did not write, from an author that I cannot ask?"

**In this chapter you will learn:**

- why a passing test suite says little when the code and the tests have the same author
- the difference between sampling a property and stating it
- how a certificate lets you use an answer without trusting whoever computed it
- how a proof does the same for a program, and what is left for a person to read
- how to read a specification and its proof in Lean, line by line
- what a proof does not settle: the statement, the model and the trusted base
- why this became practical now, and why the rest of the book needs dependent types

## A suite that passes four times

Three friends share a bill of 10.00. Money is counted in cents, so the task is to split
1000 into three whole numbers. Here are four functions that do it, from
`code/rust/examples/ch01_weak_suite.rs`:

```rust
/// Divides and forgets the remainder.
fn naive(total: u32, guests: u32) -> Vec<u32> {
    vec![total / guests; guests as usize]
}

/// Gives the whole remainder to the last guest.
fn last_pays(total: u32, guests: u32) -> Vec<u32> {
    let mut shares = naive(total, guests);
    if let Some(last) = shares.last_mut() {
        *last += total % guests;
    }
    shares
}

/// Rounds every share up.
fn round_up(total: u32, guests: u32) -> Vec<u32> {
    vec![total.div_ceil(guests); guests as usize]
}

/// Spreads the remainder, one cent each, over the first guests.
fn spread(total: u32, guests: u32) -> Vec<u32> {
    let (share, extra) = (total / guests, total % guests);
    (0..guests)
        .map(|guest| share + u32::from(guest < extra))
        .collect()
}
```

They do four different things with the cents that do not divide evenly. `naive` loses
them. `last_pays` charges them all to the last guest. `round_up` collects more than the
bill. `spread` gives one extra cent each to the first few guests, which is what a careful
waiter would do.

Now suppose that one of them arrives together with this test suite:

```rust
/// The suite that came with the code.
fn suite(split: Split) -> bool {
    split(1000, 4) == [250, 250, 250, 250]
        && split(90, 3) == [30, 30, 30]
        && split(1000, 3).len() == 3
        && split(1000, 3).iter().sum::<u32>().abs_diff(1000) <= 2
}
```

It does not look bad. It has two ordinary cases, it checks the number of shares on an
awkward case, and it even looks at the sum. The sum may be off by two, and perhaps the
line has a comment that explains it as "rounding tolerance". You could review this and
approve it.

It accepts all four functions. The first two assertions are cases where nothing is left
over, so every reasonable program agrees on them. The third counts shares, which none of
the four gets wrong. The fourth would have caught two of them if its last number had been
0. That is what a weakened assertion looks like. It is rarely `assert!(true)`. It is a
check that was once sharp and was loosened by just enough to let the code through, for a
reason that sounds sensible in isolation.

Nobody has to be malicious for this to happen. If you ask for code and tests, and you
accept when the tests are green, then loosening a test is one of the ways to be done. It
is a cheap one, and it leaves few traces.

### Saying what we meant

The suite never says what a fair split *is*. It gives examples of one, and the reader has
to guess the rule that the examples follow. We can write down the rule instead, as a
function that judges a single bill, and then search for a bill that breaks it:

```rust
/// What a fair split is, for one bill.
fn fair(total: u32, guests: u32, shares: &[u32]) -> bool {
    let least = shares.iter().min();
    let most = shares.iter().max();
    shares.len() == guests as usize
        && shares.iter().copied().map(u64::from).sum::<u64>() == u64::from(total)
        && least
            .zip(most)
            .is_some_and(|(least, most)| most - least <= 1)
}

/// The first small bill that a function splits unfairly.
fn counterexample(split: Split) -> Option<(u32, u32, Vec<u32>)> {
    (0..=200)
        .flat_map(|total| (1..=12).map(move |guests| (total, guests)))
        .map(|(total, guests)| (total, guests, split(total, guests)))
        .find(|(total, guests, shares)| !fair(*total, *guests, shares))
}
```

`fair` has three conditions: one share for each guest, shares that add up to the total,
and no share more than one cent above another. `counterexample` tries every bill up to
2.00 with up to twelve guests. The program prints what the suite and the search say of
each function:

```text
function   suite  first unfair bill
naive      passes 1 for 2: [0, 0]
last_pays  passes 2 for 3: [0, 0, 2]
round_up   passes 1 for 2: [1, 1]
spread     passes none up to 200 cents, 12 guests
```

The suite passes all four, and the search finds a bill for each of the three wrong ones.
The counterexamples are tiny: one cent for two people is enough to separate `naive` from a
correct program. This is the idea behind property-based testing, and if you take only one
habit from this chapter, take this one. A property is shorter than the examples that it
replaces, it is harder to weaken without anyone noticing, and it says what you meant.

### What the search does not say

Look at the last line of the output, though. It says "none up to 200 cents, 12 guests",
and it could not honestly say more. The search looked at 2,412 bills. A `u32` total and a
`u32` number of guests make about $1.8 \times 10^{19}$ of them. Is a bill of 42,949,672.95
for 4,000 guests split fairly? We have not looked. We are fairly sure, and the reason is
not in the 2,412 runs. We are sure because we read `spread`, saw a quotient and a
remainder, and did a little algebra in our heads.

That algebra is the part we want to get out of our heads and into a file. A test asks a
question about one input:

$$
\mathit{fair}(1000,\, 3,\, \mathit{split}(1000, 3))
$$

What we believe is a sentence about all of them:

$$
\forall\, t\; g,\quad 0 < g \;\to\; \mathit{fair}(t,\, g,\, \mathit{split}(t, g))
$$

No number of answers to the first kind of question adds up to the second, unless the
inputs are few enough to try them all. The step from one to the other needs an argument,
and an argument needs somebody to check it.

## Checking an answer instead of its author

Before we turn to arguments about programs, look at a simpler case where the author of
some result cannot be trusted and it does not matter.

You need the greatest common divisor of 1071 and 462. Somebody tells you that it is 21.
How do you know? You can check that 21 divides both numbers. That makes it *a* common
divisor, and says nothing about "greatest". You could run Euclid's algorithm yourself, but
then you did not need the somebody.

Now they say: "It is 21, and by the way, $-3 \cdot 1071 + 7 \cdot 462 = 21$." With those
two extra numbers you can settle the question with two divisions and one line of
arithmetic. Here is the reason. Any common divisor $d$ of 1071 and 462 divides every sum of
multiples of them. The left side of the equation is such a sum, so $d$ divides 21, and so $d$
is at most 21.

The program `code/rust/examples/ch01_certificate.rs` has a type for a claim of this kind:

```rust
/// The claim that `gcd` is the greatest common divisor of two numbers `a` and `b`, with
/// two numbers that prove it: `x * a + y * b == gcd`.
#[derive(Debug, Clone, Copy)]
struct Certificate {
    gcd: i64,
    x: i64,
    y: i64,
}
```

and a function that decides whether to believe one:

```rust
/// Accepts only a correct answer, whoever computed it.
///
/// `gcd` divides both numbers, so it is a common divisor. Any common divisor of `a` and
/// `b` divides `x * a + y * b`, which is `gcd`, so none is greater. A sum that does not fit
/// into an `i64` proves nothing, so it is refused.
fn check(a: i64, b: i64, claim: Certificate) -> bool {
    let Certificate { gcd, x, y } = claim;
    let sum = x
        .checked_mul(a)
        .zip(y.checked_mul(b))
        .and_then(|(xa, yb)| xa.checked_add(yb));
    gcd > 0 && a % gcd == 0 && b % gcd == 0 && sum == Some(gcd)
}
```

The two extra numbers are a **certificate**: data that makes a claim easy to check. The
producer in this program is Euclid's algorithm in its extended form, which computes them
on the way:

```rust
/// Euclid's algorithm, which also keeps track of the two factors. The checker does not
/// need to know how it works.
fn euclid(a: i64, b: i64) -> Certificate {
    if b == 0 {
        return Certificate { gcd: a, x: 1, y: 0 };
    }
    let Certificate { gcd, x, y } = euclid(b, a % b);
    Certificate {
        gcd,
        x: y,
        y: x - a / b * y,
    }
}
```

We will not go into how it works, and that is the point. You can use its result without
understanding it, because `check` stands between it and you. Replace `euclid` by a lookup
table, by a language model or by a guess, and nothing changes in what you may conclude
from an accepted claim:

```text
accepted: Certificate { gcd: 21, x: -3, y: 7 }
refused: Certificate { gcd: 7, x: -3, y: 7 }
refused: Certificate { gcd: 21, x: 1, y: -2 }
refused: Certificate { gcd: 7, x: 6028347736506389417, y: 0 }
```

The second claim gives a common divisor that is not the greatest, and the third gives the
right divisor with a wrong certificate. Both are refused. Notice that the third claim is
*true*: the greatest common divisor is indeed 21. A checker of this kind may refuse a true
claim that comes with a bad argument. What it must never do is accept a false one.

The fourth claim is the reason for `checked_mul` and `checked_add` in `check`. With plain `*`
and `+`, a release build wraps around, the sum comes out as exactly 7, and the checker accepts
a false claim. A checker is a small program, but it is a program, and it has to be right.

Three things about this arrangement are worth keeping, because they return on every page
of this book.

- **It is asymmetric.** Producing the certificate takes an algorithm that you have to
  think about. Checking it takes four comparisons.
- **The checker is all that you trust.** Its four conditions are a few lines long, and you
  can read them. The producer may be long, clever, or written by somebody you have never
  met.
- **You still have to read the claim.** `check` establishes that a number is the greatest
  common divisor. Whether that is the number you needed is up to you.

## From one answer to every answer

`check` runs again for each pair of numbers. For the bill we could do the same: call
`fair` on every result before using it, and refuse to print a wrong bill. That is a
perfectly good engineering decision, and it is what you should do when the statement is
cheap to test and a refusal is acceptable at run time.

Often it is neither. The answer to "is this index within bounds?" comes too late if it
comes when the till is already in the shop. For those cases we want a certificate for the
*function*, once, that covers every call. Such a certificate exists, and its name is
**proof**. The roles are the same as before:

| | One answer | Every answer |
|---|---|---|
| The claim | "21 is the gcd of 1071 and 462" | "`split` is fair for every bill" |
| The certificate | two numbers | a proof |
| The checker | `check`, four comparisons | a proof checker |
| Who may produce it | anyone | anyone |

For the right-hand column to work, the claim has to be written in a language that a
program can read, with a meaning that leaves no room for opinion. In that language
"$t$ and $g$ are arbitrary" must be something you can say. Rust's types cannot say it:
`fn split(total: u32, guests: u32) -> Vec<u32>` promises a vector and nothing about its
sum. Lean's types can, so we start there.

## The same bill, for every total

Here is the function in Lean, from `code/lean/Book/Ch01/Split.lean`:

```lean
/-- The first `total % guests` guests pay one cent more than the others. -/
def split (total guests : Nat) : List Nat :=
  List.replicate (total % guests) (total / guests + 1)
    ++ List.replicate (guests - total % guests) (total / guests)
```

`List.replicate n x` is the list with `n` copies of `x`, and `++` appends two lists. So
this is `spread` again, in two blocks: first the guests who pay a cent more, then the
others. Lean can run it:

```lean
/-- info: [334, 333, 333] -/
#guard_msgs in
#eval split 1000 3
```

The `#guard_msgs in` line makes Lean compare the output with the comment above it, so the
result that you see here is checked each time the book is built.

### The statement

What does it mean to split a bill fairly? The same three conditions as in Rust, except
that this time they are not a function to run but a definition of what we mean:

```lean
/-- What it means to split a bill fairly. -/
structure Fair (total guests : Nat) (shares : List Nat) : Prop where
  /-- One share for each guest. -/
  count : shares.length = guests
  /-- No cent is lost, and none is invented. -/
  exact : shares.sum = total
  /-- No two shares differ by more than one cent. -/
  close : ∀ a ∈ shares, ∀ b ∈ shares, a ≤ b + 1
```

Read it slowly, because this is the part that is for you. `Fair total guests shares` is a
**proposition**, a statement that may be true or false, about a total, a number of guests
and a list. Its three fields are what somebody has to supply to establish it. The first
two are equations. The third says that for every `a` in the list and every `b` in the
list, `a` is at most one more than `b`. Because it holds for every pair, it holds for the
largest share against the smallest.

Now compare a test with the theorem that we are after. In Lean, a test is a small theorem
about particular numbers:

```lean
example : split 1000 4 = [250, 250, 250, 250] := by decide
example : (split 1000 3).sum = 1000 := by decide
```

`example` states a proposition and proves it without giving it a name, and `by decide`
proves it by computing both sides. These two lines are unit tests in every respect, and
Lean fails to build the file if one of them is wrong. The theorem has the same form, with
variables in the places of the numbers:

```lean
theorem split_fair (total guests : Nat) (some_guest : 0 < guests) :
    Fair total guests (split total guests)
```

It reads: given any `total` and any `guests`, and given `some_guest`, which is evidence
that there is at least one guest, the list that `split` returns is a fair split. The part
after the colon is a type. It mentions the values `total` and `guests`, and it even
mentions the result of running a function on them. That is a **dependent type**, and
Part II is about types of this sort.

### The proof

You do not have to read a proof in order to rely on it. You should read this one anyway,
once, because it shows where the algebra went:

```lean
theorem split_fair (total guests : Nat) (some_guest : 0 < guests) :
    Fair total guests (split total guests) := by
  have extra_lt : total % guests < guests := Nat.mod_lt total some_guest
  constructor
  · simp only [split, List.length_append, List.length_replicate]
    omega
  · have back : guests * (total / guests) + total % guests = total :=
      Nat.div_add_mod total guests
    have all : total % guests + (guests - total % guests) = guests := by omega
    simp only [split, List.sum_append, List.sum_replicate_nat]
    calc total % guests * (total / guests + 1)
            + (guests - total % guests) * (total / guests)
        = (total % guests + (guests - total % guests)) * (total / guests)
            + total % guests := by simp only [Nat.mul_add, Nat.add_mul]; omega
      _ = total := by rw [all, back]
  · intro a ha b hb
    simp only [split, List.mem_append, List.mem_replicate] at ha hb
    omega
```

Between `by` and the end stands a script of *tactics*, commands that build the proof step
by step. This is what they do.

- `have extra_lt : …` establishes a fact on the way: a remainder is smaller than the
  divisor. The library has it as `Nat.mod_lt`, which needs to know that the divisor is not
  zero, and this is where `some_guest` is used.
- `constructor` splits the goal into the three fields of `Fair`. Each of the bullets that
  follow proves one.
- **The count.** `simp only [...]` rewrites with the listed facts and nothing else: the
  definition of `split`, the length of an appended list, the length of `replicate`. What
  remains is $r + (g - r) = g$, with $r$ for the remainder. `omega` is a decision
  procedure for linear arithmetic over whole numbers, and it closes the goal with the help
  of `extra_lt`. Without that fact it would fail, and rightly: subtraction of natural
  numbers stops at 0, so the equation is false for $r > g$.
- **The sum.** `back` is the law of division with remainder, $g \cdot q + r = t$. The
  `calc` block then writes the algebra down as a chain of equations. The sum of the two
  blocks is $r(q + 1) + (g - r)q$, that equals $(r + (g - r))q + r$, and with
  $r + (g - r) = g$ this is the left side of `back`.
- **The difference.** `intro a ha b hb` names two shares and the evidence that they are in
  the list. After rewriting, that evidence says that each of them is $q + 1$ or $q$, and
  `omega` tries the four combinations.

Nothing here is deep. It is the argument that convinced us when we read `spread`, with no
step left out. What has changed is who checks it. If you delete a line, or replace
`total / guests + 1` in the function by `total / guests + 2`, Lean refuses the file.

### A wrong program does not get a proof

The other three functions cannot be given this theorem, however hard somebody tries. For
`naive`, Lean will confirm that as well:

```lean
def naive (total guests : Nat) : List Nat :=
  List.replicate guests (total / guests)

theorem naive_unfair :
    ¬ ∀ total guests, 0 < guests → Fair total guests (naive total guests) := by
  intro claim
  have lost : (naive 1 2).sum = 1 := (claim 1 2 (by decide)).exact
  exact absurd lost (by decide)
```

The statement starts with `¬`, "not": it is not the case that `naive` is fair for every
bill. The proof assumes that somebody claims it (`intro claim`), asks the claim about one
cent and two guests, and takes the field `exact` of the answer, which says that the shares
add up to 1. They add up to 0, and `decide` sees that by computing. The counterexample
that the search found has become the core of a proof.

This is the difference that matters for code from an untrusted source. A weak suite
accepts `naive`. The theorem cannot be weakened from the inside. Whoever wants to pass
with `naive` has to change the *statement*, and the statement is a few lines long and is
the one thing that you read.

## Code that carries its proof

The arrangement has a name and a history. In 1997 George Necula published *Proof-Carrying
Code*. He was looking at programs that arrive from elsewhere and run with high privileges,
such as packet filters loaded into an operating system's kernel. The kernel publishes a
safety policy. The producer of the code sends, along with the code, a proof that it keeps
to the policy. The kernel does not trust the producer, the compiler or the network. It
runs a small proof checker, and if the proof is valid for this code and this policy, it
loads the code.

![A producer that nobody trusts, a checker that is small, and a person who reads the statement.](../images/ch01-carrying-proof.svg)

Replace the network by a language model and the picture stays the same, and it answers the
question from the start of this chapter. For code that comes with a proof, a person reads
the statement, and a program reads the proof. Nobody has to read the code in order to know
that it meets the statement. (There are many other reasons to read it: to maintain it, to
judge its design, to learn from it.)

Compare what a reviewer relies on in each of the three situations:

| The change comes with | You read | You rely on |
|---|---|---|
| tests by the same author | the code and the tests | your attention, and the choice of cases |
| tests that you own | the code, less closely | the choice of cases |
| a proof | the statement | the checker, and what it takes for granted |

The last row is the subject of this book. It is not free of trust. It moves the trust to
places that are small and that do not change with every pull request.

> [!IMPORTANT]
> The person who asks for the code should own the statement. If the same agent writes the
> program, the theorem and the proof, and nobody reads the theorem, you are back at the
> suite that passes four times.

## What is left to read

A checked proof is strong evidence, and it is evidence for exactly one sentence. Three
gaps lie between that sentence and a till that charges the right amount.

**The statement may not say what you meant.** Two days after Rattle's release, Modestas
Valauskas described three programs that its parser rejects and that its authors surely
meant to accept. One of them is a `match` arm with an attribute in front of a character
literal. The parser is formally verified, and Valauskas does not dispute the proof: the
parser does what the grammar says. The grammar says something slightly different from what
was intended. For our bill, imagine that `Fair` lacked its second field. Every proof would
still check, and `naive` would be certified as fair.

**The model may not be the program.** The theorem is about the Lean function `split`. The
till runs the Rust function `spread`. They look alike, but one of them counts with natural
numbers that never overflow and the other with `u32`. They also disagree about a table
with no guests. In Rust, `total / guests` panics when `guests` is zero. In Lean, division
by zero is defined to give zero, the remainder is then the whole total, and `split`
cheerfully returns a list of one-cent shares for nobody:

```lean
/-- info: [1, 1, 1] -/
#guard_msgs in
#eval split 3 0
```

The theorem says nothing about this case, because of its hypothesis `0 < guests`. That is
honest, but only if whoever calls the Rust function respects the same condition, and
nothing that we have written makes them.

**Something is taken for granted.** Lean's verdict rests on Lean's kernel, on the axioms
that the proof uses, and on the machine that ran it. Lean can print the axioms:

```lean
/-- info: 'Ch01.split_fair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms split_fair
```

These two belong to Lean's standard foundation, and Chapter 14 explains them. If a
proof somewhere underneath had been skipped with `sorry`, the list would show `sorryAx`.

TPO lived with the second gap. It proved theorems about a Lean model, tested the Rust code
against the model, and said so (TPO, Chapter 31). That is a
respectable method, and it is used in industry. The authorization language Cedar has a
model in Lean with proofs about it, and production code in Rust that is tested against the
model on random inputs. According to the authors' paper, the proofs turned up 4 bugs in
one component, and the two kinds of random testing turned up 21 more in various parts. The
moral of those numbers is not that testing beats proof. It is that the two
look in different places.

This book is about closing the second gap as well: about languages in which the theorem is
about *the program itself*. Among the relatives of Rust, **Rattle** goes furthest in this direction. It
looks like Rust, its contracts are dependent types over the values of the program, its
proofs are written in a proof assistant called **AnTT**, and its compiler has a proof that
the executable's bytes do what the program says. It is also a research preview, whose
authors advise against using it in production, and we will be as interested in its limits
as in its successes.

## Why now

None of this is a new idea, so it is fair to ask why it should matter more this year than
it did ten years ago. The answer has to do with cost.

The classic data point is seL4, an operating system kernel whose C code was proved correct
in 2009. The kernel has 8,700 lines of C, of which 7,500 were verified. The proof took
200,000 lines, "manually written, machine checked", and the whole project about 25
person-years. That is a triumph, and it also tells you why your team never considered it.

Now compare a paper from September 2026. A group around Microsoft's cryptographic library
SymCrypt reports 237,000 lines of Lean that establish safety, the absence of panics, and
functional correctness for 16,700 lines of Rust. The proportion is of the same order, more
than ten lines of proof for each line of code. The difference is in who wrote the lines:
"Agents autonomously write formal proofs, which are independently verified by the Lean
kernel." Formalizing the standards, on the other hand, "still requires expert design and
review."

Proofs are an unusually good job for a machine that is productive and unreliable. A proof
that does not work is refused, at once and with a reason, so an agent can try again
without anyone looking. A proof that works needs no review, however strange it looks. The
two weaknesses that make generated code hard to use, its volume and its occasional
confident mistake, do no harm on the far side of a checker. What does not get cheaper is
deciding what to prove.

> [!NOTE]
> This argument is about proofs, not about statements. An agent that may also edit the
> statement has the same way out as an agent that may edit the tests. Chapters 19 and 20
> come back to it with examples.

## Why dependent types

We have used the words "statement" and "proof" as if any notation would do. The rest of
the book commits to one, and here is the reason in brief.

A statement about a program has to talk about values: *this* list has *that* sum. So the
language of statements needs all the vocabulary of the programs, and then quantifiers on
top. There are two ways to provide it. One is to have two languages, a programming
language and a logic, and a tool that connects them. Several verification tools for Rust
work in this way, with an automatic solver behind them, and Chapter 17 looks at them.

The other way is to notice that a type system is already a language of statements with a
checker, and to let types mention values. Then the claim "`split` is fair" is a type, a
proof of it is a program of that type, and the proof checker is a type checker. You know
this correspondence from Curry and Howard, and Chapter 3 goes over it again. Its practical
consequence is that there is one small thing to trust, and that everything else, from
tactics to automation to language models, only has to produce terms for it.

Rattle takes the second way for its contracts. This is a function from Rattle's own guide,
with the contract that Chapter 2 will prove:

```rattle
#[total]
pub fn max(x: u8, y: u8) -> u8
    ensures { result ≡ specs.larger x y }
{
    if x < y { y } else { x }
}
```

The text in braces after `ensures` is a dependent type. It mentions the arguments and the
result, and the crate does not build until there is a term of that type.

## Common confusions

**"A proof is just a very thorough test suite."** A suite looks at points, and a proof
covers a quantifier. The difference shows when you ask what a passing run excludes. For
`spread`, the search excluded 2,412 bad bills. The theorem excludes all of them, including
those that nobody would think of trying.

**"If the proof was generated, I have to review the proof."** You have to know that the
checker accepted it, for the statement you read, without axioms that you did not expect.
Its text can be as ugly as it likes. This is the one place in software where "I did not
read it" is a reasonable thing to say about a dependency.

**"So tests are obsolete."** A statement can be wrong, and running the program on a few
bills is the quickest way to notice. In this chapter the property was *found* by thinking
about examples, tried out by a search, and only then proved. That order is a good habit.
Tests also reach what no statement covers: the printer, the network, the operating system.

**"The Lean theorem proves the Rust function."** It does not. It proves a Lean function
that resembles the Rust one. Closing that gap takes a tool that knows both, and it is why
the next chapter starts with a different language.

## Summary

- When code and tests have the same author, a green suite can mean that the code is right
  or that the suite was made to fit it. Weakened assertions look reasonable one at a time.
- A property states the rule that examples only illustrate. Searching for a counterexample
  is cheap and finds a lot, and it covers the inputs that it tried.
- A certificate makes a claim checkable without trusting its producer. The checker may
  refuse true claims, and must never accept false ones.
- A proof is a certificate for a statement about every input. A person reads the
  statement, and a small program reads the proof.
- A checked proof leaves three things open: whether the statement says what you meant,
  whether the thing you proved is the thing you run, and what the checker takes for
  granted.
- Machines are good at producing proofs, because a wrong one is refused immediately.
  Nothing similar protects a wrong statement.

## Exercises

1. The fourth assertion of `suite` allows the sum to be off by 2. Which of the three wrong
   functions does it reject if you change the 2 to a 0? Which one still passes, and which
   field of `Fair` does it violate?
   *Hint:* run the program with the change. Then compare what `last_pays` does with 1000 for
   3 and with 1001 for 3.
2. `counterexample` starts at one guest. Change it to start at zero and explain what
   happens with each of the four functions. Then decide what `split` *should* do for an
   empty table, and express your decision as a change of the Rust signature.
   *Hint:* `std::num::NonZeroU32` moves the condition `0 < guests` from a hypothesis into a
   type.
3. Write a checker for the claim "`sorted` is the list `input` in ascending order". Check
   it against a producer that drops duplicates and one that returns an empty list. What
   certificate would let the checker avoid sorting anything itself?
   *Hint:* besides the sorted list, let the producer send, for each position, the index in
   `input` that the element came from. The checker has to see that no index is used twice.
4. Add a field `first_pays_most : ∀ a ∈ shares.head?, ∀ b ∈ shares, b ≤ a` to `Fair` and
   repair the proof. Does `last_pays` satisfy the new field for 1000 and 3?
   *Hint:* `List.head?` returns an `Option`, and `∀ a ∈ o` for an option means "for the
   value, if there is one". Distinguish the cases `total % guests = 0` and
   `total % guests > 0`.
5. State, without proving it, a theorem that says that `split` never charges a guest more
   than the whole bill. Is it a consequence of `Fair`, or do you need to look at `split`?
   *Hint:* what does `exact` say about a list of natural numbers that has a member larger
   than its sum?
6. Take a function from a project of yours that you would not want to be wrong. Write down
   in one sentence, with "for every", what it should do. Then list the inputs for which
   the sentence is false or unclear.
   *Hint:* if the list is empty, look for zero, for the empty collection, for the largest
   value of the type, and for two arguments that are the same object.
