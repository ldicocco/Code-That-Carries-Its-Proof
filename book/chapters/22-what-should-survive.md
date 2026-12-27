<!-- verified: rattle 3237c14 -->
# Chapter 22 · What Should Survive

Rattle may be forgotten in two years. It was published as an experiment, it runs on one platform, and its
own documentation lists what is missing with more patience than most products show for their features.
Nobody has to learn it for its own sake, and this book has said so from its first page.

The question with which it began will not be forgotten, since it gets more pressing every month. Who
reads all this code? This chapter separates the answer from the experiment. Some parts of Rattle are details.
Some are bets that may be lost. And some are ideas that were right before Rattle existed and will be right
after it, and you can use most of those on Monday, in the language in which you already work.

**In this chapter you will learn:**

- seven ideas from this book that do not need Rattle
- how to use each of them in Rust today, and where it stops short of a guarantee
- which of Rattle's bets are open, and what would settle them
- what may reach Rust itself, with the state of December 2026
- how to spend one afternoon with one function, and what you will know after it

## Seven ideas

Each idea comes with three short paragraphs: what it is, what Rattle makes of it, and what you can do on
Monday. The Rust code is one program, `code/rust/examples/ch22_monday.rs`.

### 1. The statement is not the proof, and not the code

A program, what it promises, and the reason why it keeps the promise are three texts. They have different readers. People must read
the second, machines can read the third, and if one author may change all three, none of them means much.

*In Rattle* the contract stands at the function, the definitions are in `specs/` and the proofs in `proofs/`. Chapter 20 puts the first two out of the
prover's reach.

*On Monday*, give your most important property a name and a module of its own:

```rust
/// What a fair split is. A change of this module needs a second person.
mod statement {
    /// The shares add up to the bill, and no two differ by more than a cent.
    pub fn is_fair(total: u32, shares: &[u32]) -> bool {
        let sum: u64 = shares.iter().copied().map(u64::from).sum();
        let (least, most) = (shares.iter().min(), shares.iter().max());
        sum == u64::from(total)
            && least
                .zip(most)
                .is_some_and(|(least, most)| most - least <= 1)
    }
}
```

The comment is a wish. A `CODEOWNERS` file or a rule of your CI makes it an arrangement. After that, a pull request
that changes what "fair" means looks different from one that changes how it is achieved.

### 2. Clever search, simple check

Finding an answer and checking it are different jobs. The first may be done by anybody, with any trick. The second should be short enough to be read.

*In Rattle* the pattern is everywhere: a tactic and the kernel (Chapter 14), a register allocator and its checker (Chapter 18), an
agent and the gate.

*On Monday*, check the result at run time, where checking is cheap. This was the first example of the book:

```rust
/// Shares that have been checked. Outside this module there is no other way to make one.
struct Fair(Vec<u32>);

impl Fair {
    fn check(total: u32, shares: Vec<u32>) -> Option<Self> {
        statement::is_fair(total, &shares).then_some(Self(shares))
    }
}
```

Whoever holds a `Fair` knows that somebody has looked. The code that computes the shares can be replaced, by you or by a machine, and
a wrong answer will be refused. This works for a sorted list, a schedule, a route or the parse of a file. It costs a check on
every call, and it can say no in the middle of a day. A proof says it before.

### 3. Types that say more

A type can exclude values that make no sense. What cannot be built does not have to be handled.

*In Rattle* types may mention values, and a contract is a type of this kind (Chapter 5). A ghost field keeps a fact beside the
data (Chapter 9).

*On Monday*, use a private field and one constructor:

```rust
/// A discount of at most 100 percent.
#[derive(Clone, Copy)]
struct Percent(u8);

impl TryFrom<u8> for Percent {
    type Error = &'static str;

    fn try_from(percent: u8) -> Result<Self, Self::Error> {
        if percent <= 100 {
            Ok(Self(percent))
        } else {
            Err("more than everything")
        }
    }
}

/// `guests` cannot be zero, so there is nothing to check and nothing to go wrong.
fn split(total: u32, guests: NonZeroU32) -> Vec<u32> {
    let (share, extra) = (total / guests, total % guests);
    (0..guests.get())
        .map(|guest| share + u32::from(guest < extra))
        .collect()
}
```

`split` has no `if guests == 0`, and nobody will ask for a test of it. Rust knows no type `Percent` that a compiler understands, so the fact lives in one
module, and that module has to be right. The invariant is a comment. But it is one comment, and not one for each caller.

### 4. An operator is a claim

`a + b` says that the sum fits. `xs[i]` says that there is an `i`-th element, and `n as u32` says that nothing gets lost. In most
languages nobody hears these claims until one is false.

*In Rattle* each of them is a goal (Chapter 8). They were the first goals that you saw, and the binary search of Chapter 11 shows that they find
mistakes in old code.

*On Monday*, let clippy hear them, at least where money is counted:

```rust
/// In this module, clippy refuses every `+`, `-` and `*` that could overflow.
#[deny(clippy::arithmetic_side_effects)]
mod money {
    use super::Percent;

    pub fn sum(amounts: &[u32]) -> Option<u32> {
        amounts
            .iter()
            .try_fold(0_u32, |sum, &cents| sum.checked_add(cents))
    }

    /// The discount is rounded down to a whole cent.
    pub fn after_discount(price: u32, percent: Percent) -> Option<u32> {
        let hundredths = u64::from(price).checked_mul(u64::from(percent.0))?;
        price.checked_sub(u32::try_from(hundredths / 100).ok()?)
    }
}
```

The lint is strict and tiring in a whole project. In a module of a hundred lines that computes invoices it is not. It does not
prove that the sum fits. It makes you say what happens if it doesn't.

### 5. What must not be forgotten

Some values are promises: a day that has to be closed, a transaction, a lock, a voucher that somebody has paid for.

*In Rattle* a type is linear unless it says otherwise, and forgetting is an error (Chapter 10).

*On Monday* you have the three devices of Chapter 10. `#[must_use]` warns, a consuming `close(self)` gives the end a name, and a destructor can
complain:

```rust
/// An open day. Whoever opens one has to close it.
#[must_use = "a day has to be closed"]
struct Day {
    cash: u32,
    closed: bool,
}

impl Day {
    fn open(cash: u32) -> Self {
        Self {
            cash,
            closed: false,
        }
    }

    fn close(mut self) -> u32 {
        self.closed = true;
        self.cash
    }
}

impl Drop for Day {
    fn drop(&mut self) {
        debug_assert!(
            self.closed || std::thread::panicking(),
            "nobody has closed this day"
        );
    }
}
```

None of them is a guarantee. A fourth one comes close, and Rust's own `thread::scope` uses it. Do not give the value
away at all. Lend it:

```rust
/// Lends a day to `work` and closes it. The borrower can't keep it, and can't forget to close it.
fn with_day<T>(cash: u32, work: impl FnOnce(&mut Day) -> T) -> (T, u32) {
    let mut day = Day::open(cash);
    let done = work(&mut day);
    (done, day.close())
}
```

The caller gets a `&mut Day`. It cannot be kept, and to forget a reference does no harm. The end is written once, in the function that also wrote the beginning. Only a panic in between
can still skip it.

### 6. Effects belong in the signature

If a function cannot reach the network, you need not search it for a call to the network.

*In Rattle* a function without a mark does no input or output, and the compiler sees to it (Chapter 13).

*On Monday*, pass what may be used as an argument:

```rust
/// Writes where it is allowed to, and the signature says so.
fn report(out: &mut impl Write, cash: u32, shares: &Fair) -> io::Result<()> {
    writeln!(out, "in the drawer: {cash}")?;
    writeln!(out, "each pays: {:?}", shares.0)
}
```

This is a convention. In Rust, any function can open a file without telling anybody. There is one place where a compiler helps: put your core
into a crate with `#![no_std]`. Without the standard library there is no `println!`, no `File` and no clock, except through a
dependency or `unsafe`, and both are easy to search for.

### 7. Attack the statement, and write the page

A verdict is about a statement. So the statement needs what we give to code: somebody who tries to break it, and
documentation that says what it does not do.

*In Rattle* and in every other tool of this book it is the same, and none of them does it for you. Chapter 19 has six ways to say too little, and
Chapter 21 has a page.

*On Monday*, run mutants. `cargo mutants` changes your functions one after the other and reports the changes that no test has noticed. For a
project with tests it is the shortest way to see what the tests promise. And then write the page with the four paragraphs: what is
proved or tested for all cases, what it rests on, what was only tried, what is not covered. It fits into a README.

### Which one first?

If you have time for one only, take the seventh. It needs no tool, it works in every language, and it shows you which of the other six you
need. If code is written for you by a model, take the first one as well, before you do anything else.

| Idea | Price on Monday | What Rust cannot promise |
|---|---|---|
| statement apart | a file and a rule | that the tests cover every input |
| search and check | a check on each call | that the answer is never "no" |
| types that say more | a newtype and a constructor | that the module itself is right |
| operators are claims | a lint, some `?` | that the sum fits |
| not forgotten | a closure or a bomb | that the end is reached |
| effects in the signature | one more parameter | that nobody goes around it |
| attack and page | an afternoon, again and again | that you have thought of everything |

## Bets that are still open

The seven ideas are safe. Rattle also makes decisions with which reasonable people disagree. For each of them we say what would settle it, and we
do not predict, except in the personal view at the end of this section.

**A language of its own, or annotations for Rust?** Chapter 17 has four tools that stay with Rust and its crates. Rattle left, and got a
proof that goes down to the bytes and types that rustc does not have. *What would settle it:* a program of some size that somebody maintains for two years in both ways. If the
missing crates cost more than the missing guarantees, Rattle has lost this bet.

**Proof terms, or a solver that one believes?** Verus and Dafny ask a solver and go on (Chapter 15). It is fast, and people like it. AnTT and Lean
want a proof that a small program reads. *What would settle it:* faults. If wrong verdicts of solvers stay rare and harmless, their speed wins. If
machines learn to provoke them, as in Chapter 20, small checkers win.

**One prover, or many?** AnTT has been public for ten days, and its main user is Rattle. Lean has a community, several kernels and a large library of
mathematics. Rattle needs statements about memory and machines more than it needs mathematics, so it may get along without. *What would settle it:* whether outsiders
find the next fault in AnTT, and how long that takes.

**Dependent types for people, or for machines only?** Maybe most programmers will only read contracts, in a notation that hides the theory. Then the type
theory becomes something like an assembly language, which is necessary and unseen. *What would settle it:* whether reviewers can say in their own words what a contract promises. If
not, a nicer notation is not enough.

**Down to the bytes?** A proof about the source leaves the compiler to be trusted, and compilers are good. For a till that is plenty. For a bootloader, or for a program for which somebody
pays attackers, it may not be. *What would settle it:* the price. If it costs nothing extra because a machine has written that proof once, nobody will ask whether it is needed.

There is a sixth bet, and it is not Rattle's alone: that people will read statements if there are few enough of them. This book has assumed it on
every page. We do not know it.

### A personal view

The rest of this book says "we" and leaves the bets open. This section is my own opinion.

I expect Rattle to lose the first bet. Few teams will give up rustc and crates.io for a guarantee
that they have lived without, and the tools of Chapter 17 ask for much less. But what it tried will
come back in pieces: a contract at the function, a goal at every `+`, a value that must not be
forgotten. I would like to see them in Rust, and the notation matters little to me.

On the second bet I side with the small checkers. A model that is rewarded for a green result will
try every way to get one, so the judge has to be something that people can read and repair. This
book had a lesson of its own. Three checkers in its examples accepted false claims, because a sum
could wrap around, and this was noticed only when the finished book was read once more. They had
about ten lines each. I do not want to take a large one at its word.

The sixth bet worries me most. When proofs cost nothing, the statement is all that is left to read,
and it will be tempting to let a machine write that too, and to nod. Both mistakes in the till of
Chapter 21 were in the statement, and each was found only because somebody asked a question that no
tool had asked. So that is where I would spend my time: less on learning one prover well, and more
on saying exactly what I want.

## What may come to Rust

Some of these ideas are on their way into Rust. This is the state on 27 December 2026, and it will be out of date when you read it. The links are in
Appendix I.

| What | State | What it would give |
|---|---|---|
| contracts, `#[contracts::requires(…)]` and `ensures` | an experiment on nightly, which the language team approved in January 2025. The issue names no date for more, and an RFC is needed first | one notation for Kani, Verus, Creusot and tests |
| ownership in contracts | a goal of the project for 2026, without funding of its own | clauses about who owns which memory |
| pattern types, `u32 is 0..4096` | on nightly for the compiler's own use, and marked to stay unstable until there is a new proposal | `Percent` from above, with a compiler that understands it |
| types that cannot be moved or forgotten | a goal for 2026 and 2027, with traits such as `Move` and `Forget`. The experiment is not approved yet | destructors that are certain to run. Values that *must* be used are further away |
| a verified standard library | a contest of the Rust Foundation and Amazon, since November 2024. Kani, VeriFast, Flux, ESBMC, KMIR and RAPx are accepted, and more than 450 pull requests came from outside. Atomics and `Arc` are open | trust in the crate that everybody uses |

The first four have something in common. None of them brings a prover into the compiler. They give the language a place where a
statement can stand, and leave the proof to others. If you believe the first of the seven ideas, that is the right way around.

Note where the pressure comes from. The people who run the contest write that it "is what convinced the Rust language team to accept contracts as an experimental
language feature". Tools came first, and the notation followed.

## A practice for next month

Seven ideas are too many for a start. So here is one afternoon with one function.

**Choose** the function in your code base that would cost the most if it were wrong, and that is shorter than a page. In our till it may be
this one:

```rust
/// What a guest pays after a discount, in cents. The discount is rounded down.
pub fn after_discount_before(price: u32, percent: u32) -> u32 {
    price - price * percent / 100
}
```

**Write down what it promises,** first in a sentence. The guest gets the discount that was promised, and rounding costs them less than a cent. Then as a
property, for all inputs:

```rust
/// The discount is `percent` of the price, less a part of a cent.
fn check(after_discount: fn(u32, u32) -> u32) {
    let price: u32 = kani::any();
    let percent: u32 = kani::any();
    kani::assume(percent <= 100);

    let pays = after_discount(price, percent);

    assert!(pays <= price, "a discount makes nothing dearer");
    let given = u64::from(price - pays) * 100;
    let promised = u64::from(price) * u64::from(percent);
    assert!(given <= promised, "nobody gets more than was promised");
    assert!(promised < given + 100, "nobody loses a whole cent");
}

#[kani::proof]
fn before() {
    check(after_discount_before);
}

#[kani::proof]
fn after() {
    check(after_discount);
}
```

The sentence often changes while you write the property. Here the question was what counts as a percentage. Is 120 one? We decided that it is not, and that
decision is now a line that one can read.

**Give it to a tool that searches.** Kani took three seconds on our machine:

```text
VERIFICATION RESULT:
 ** 1 of 18 failed
Failed Checks: attempt to multiply with overflow
 File: "src/lib.rs", line 9, in after_discount_before
```

For a price of 4,294,967,295 cents, says the counterexample below it. The smallest price for which it happens is 429,496.73 with a discount of 100 percent. No restaurant has such a bill.
But the function is called `after_discount`, and not `after_discount_in_a_restaurant`, and the next person will use it for houses. In a release build it does not even panic.
It gives a wrong price.

**Repair it, and ask again:**

```rust
/// What a guest pays after a discount, in cents. The discount is rounded down.
pub fn after_discount(price: u32, percent: u32) -> u32 {
    let discount = u64::from(price) * u64::from(percent) / 100;
    price.saturating_sub(u32::try_from(discount).unwrap_or(u32::MAX))
}
```

```text
VERIFICATION RESULT:
 ** 0 of 18 failed

VERIFICATION:- SUCCESSFUL
```

That was the whole of the function, for all of its $2^{32}$ prices and 101 percentages, in five seconds. There is no loop, so there is no bound to think
about.

**Then ask something that you had not asked.** Can a dish that costs more become cheaper than another by a discount? With rounding one is
never sure. This is a statement about two calls, and it is a good one for Lean and a model of the function:

```lean
/-- What a guest pays after a discount. The discount is rounded down. -/
def afterDiscount (price percent : Nat) : Nat := price - price * percent / 100
```

```lean
/-- What costs more without the discount does not cost less with it. -/
theorem dearer_stays_dearer {cheap dear percent : Nat}
    (h : cheap ≤ dear) (p : percent ≤ 100) :
    afterDiscount cheap percent ≤ afterDiscount dear percent := by
  obtain ⟨more, rfl⟩ := Nat.exists_eq_add_of_le h
  have small : more * percent ≤ more * 100 := Nat.mul_le_mul_left more p
  have fits : cheap * percent ≤ cheap * 100 := Nat.mul_le_mul_left cheap p
  simp only [afterDiscount, Nat.add_mul]
  omega
```

It holds, for prices of any size. You can write this proof, or let an agent write it. For the statement you have to think yourself. While we did, another question came up that no tool had raised. Ten coffees
for 5 cents each, with 10 percent off: if each line is rounded, the guest pays 50 cents, and if the sum is rounded, 45. Which of them did the owner promise?

You will know more about this function after the afternoon than about any other in your code base. One mistake is repaired, one sentence in the documentation is precise, and there is one
question for somebody who is not a programmer. That is a normal result.

## Where to go on

- **More type theory.** *Types, Proofs and Ownership* builds most of what this book has only used, from the first inference rule to borrow checking.
  After it, the first chapters of *Homotopy Type Theory* are readable, and they explain why AnTT is as it is.
- **More Lean.** *Theorem Proving in Lean 4* is free and has exercises. Learn `omega`, `simp` and `grind`, and prove something about your own code early, even if it is
  small.
- **More program logic.** Take one of the tools of Chapter 17 and verify the function that you have chosen above. Kani is the quickest to try. Verus and Creusot ask more of
  you, and give more.
- **More compilers.** CompCert's papers are the best place to see how the proof of Chapter 18 looks when the language is real.
- **Rattle itself.** Read `GUIDE.md` first, then run an example, then `THREAT_MODEL.md`, which is the best of its documents and useful for people who will never write a line
  of Rattle. Leave `REFERENCE.md` for looking things up. Appendix A gets you a compiler.

The links are in Appendix I.

## Common confusions

**"So the message is: use Rattle."** No. The message is that a program should come with a statement that somebody has read, and with evidence that somebody else can check. Rattle is
the most complete example that we have found, and a young one.

**"So the message is: wait until this is in Rust."** No again. Nothing in the seven Mondays needs a new feature.

**"Proof makes tests superfluous."** Chapters 18 to 21 say otherwise. Tests are for the edges, for the model of the machine, and for the statement itself.

**"Soon machines will write the statements as well."** They will write good drafts, and they do already. But a statement is about what somebody wants. A machine can ask you better questions
about it. The answer stays yours.

## Summary

- Seven ideas do not depend on Rattle: a statement of its own, search with a simple check, types that say more, operators as claims, promises that are not forgotten, effects
  in the signature, and an attack on the statement with a page at the end.
- Rust can do a part of each today. The table in this chapter says which part is missing.
- A value that is lent and not given away has an end that nobody can forget. This is the strongest device that Rust has for it.
- Rattle's bets are open: a language of its own, small checkers, a new prover, dependent types for reviewers, proofs down to the bytes. Each has a test that would settle it.
- Contracts, pattern types and types that cannot be forgotten are experiments or plans in Rust. All of them give a statement a place, and none brings a prover.
- One function, one sentence, one property, one tool, one afternoon. This is enough to begin with.

## Exercises

1. `after_discount` accepts a percentage of 120. What does it return? Prove your answer with a harness for Kani, and then decide whether you want this or a type.
   *Hint:* `kani::assume(100 < percent)`.
2. In `ch22_monday.rs`, open a day in `main` and do not close it. What do you hear from rustc, from a debug build and from a release build?
   *Hint:* try `let day`, `let _day` and `Day::open(1);` on a line of its own.
3. Prove in Lean that one discount on two dishes together is never worse for the guest than two discounts.
   *Hint:* `afterDiscount (a + b) p ≤ afterDiscount a p + afterDiscount b p`. The proof of `dearer_stays_dearer` has all that you need.
4. Take one of the five bets and write down what you expect. Then write down what you would have to see to change your mind, and put a date on it.
   *Hint:* if you find nothing that would change your mind, it is not a bet.
5. Spend the afternoon.
   *Hint:* the function that you do not want to choose is probably the right one.
