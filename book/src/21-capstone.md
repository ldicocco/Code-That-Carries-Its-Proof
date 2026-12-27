<!-- verified: rattle 3237c14 -->
# Capstone: a Till with a Proof

You have seen the parts of this program for twenty chapters: a bill that is split, a voucher that may be
used once, a receipt whose lines add up to its total. Here they become one small program. It reads the
events of a day, keeps the till, says what lies in the drawer and whose it is, and it has a proof that no cent was
lost on the way.

The order of work is the point of the chapter. The statement comes first, and it is attacked before
there is any code. Then come the types, since good types remove most of what is left to prove. The code is
the third step, and it looks like any other code. The proofs come last, and there is not much to see. The last thing that we
make is a page of plain English, which says what all this is worth.

You will also see two mistakes, and both are in the statement. A law finds the first, and a lazy
program the second.

**In this chapter you will learn:**

- how requirements in English become definitions, clauses and types, and which of them do not
- how to try out a statement in Lean before there is a program
- how to choose types so that few goals remain, and how to count what each choice was worth
- how to divide a program into a proved core and a thin edge that talks to the world
- how to work through a list of open goals in a sensible order
- how to write down what a verdict covers, on one honest page

## What the till must do

This is what the owner of the restaurant said, put into sentences with numbers:

1. A day is a list of events. Somebody pays for a meal, gets money back, buys a voucher, pays with a voucher,
   or leaves a tip.
2. The money in the drawer belongs to three parties: to us, to the guests who hold vouchers, and to
   the staff.
3. Nobody gets back more than we have earned, and nobody pays with a voucher that has not been sold.
4. The till counts up to 42,949,672.95.
5. If a line of the day cannot be, say which one. Change nothing because of it.
6. No cent is lost. What came in is what is there and what went out.
7. The tips are divided fairly among the staff.
8. A day that has been opened is closed.
9. The day comes as a text file, and the result is printed.

Nine sentences, and they do not all go to the same place. This is worth a table, before anything else is
written:

| Sentence | becomes | where |
|---|---|---|
| 1, 2 | two types, `Event` and `Books` | `src/lib.rt` |
| 3, 4 | a function `apply`, which may say `None` | `specs/` |
| 5 | a function `run`, and a clause that mentions it | `specs/`, a contract |
| 6 | a clause, which follows from the others | a contract |
| 7 | nothing new: `split_into` of Chapter 16 has a proof | another crate |
| 8 | a type that cannot be dropped | `src/lib.rt` |
| 9 | nothing that is proved | `main.rt`, tests |

The last line is the important one. It will be the third paragraph of our page at the end, and it is easier
to write now than after three days of work.

## Attacking the statement

Before there is a program, the statement is only data and functions. Any language that can compute will do to try
it out. We take Lean, because it answers at once. These are the types, and what lies in the drawer:

```lean
{{#include ../../code/lean/Book/Ch21/Till.lean:event}}
```

Here is a first draft. It says what each event does to the books, and has three examples:

```lean
{{#include ../../code/lean/Book/Ch21/Till.lean:draft}}
```

The examples pass. (`ifItFits` is sentence 4: the same books, or `none` if they are too much for the till.
`foldlM` goes through the list and stops at the first `none`, as `?` would do in Rust. TPO, Chapter 20, says why both are the
same idea.) This is where one would like to begin
with the code.

### A law

Sentence 6 is of another kind than the others. It does not say what the till does. It says something that has to
be true of it, whatever it does. Such a sentence is called a **law**, and it is the best thing that you can have
for testing a specification, since it says the same thing in another way:

```lean
{{#include ../../code/lean/Book/Ch21/Till.lean:money}}
```

Now try to prove it for the draft. The induction gets stuck at the refund, and for a good reason:

```lean
{{#include ../../code/lean/Book/Ch21/Till.lean:hole}}
```

`500 - 2000` is 0 for natural numbers. In our books, the guest got 5 euros back. From the drawer they got 20, and
the other 15 come out of the staff's tips or somebody's voucher. Sentence 3 forbids it, and the draft had it for vouchers only.
A program that was written from this draft, and proved, would be a proved till that gives other people's
money away. The cause is in Chapter 19 under "Arithmetic of another kind".

The repair is one line in `apply`:

```lean
{{#include ../../code/lean/Book/Ch21/Till.lean:apply}}
```

And now the law has a proof, in about twenty lines with its lemma. Note that this proof is about the specification. There is still no program.

### A lazy program

The second mistake is about sentence 5. In our own first contract, `whole_day` had two clauses, in the usual form.
In Lean they are:

```lean
{{#include ../../code/lean/Book/Ch21/Till.lean:two_clauses}}
```

It says that good books are right and that an error means something. Yet the lazy program under it is accepted.
It says of every mistake that it is in line 0. Sentence 5 asks for *which* line, and the contract only
says that there is one. If you use such a contract, you do not notice. The program works, and its proof goes through.
We noticed only when we wrote the caller, who wants to print the number and has no fact about it.

One could add a third clause about the line. It is better to have fewer. The specification itself can count:

```lean
{{#include ../../code/lean/Book/Ch21/Till.lean:run}}
```

Then the contract is one equation: the result of the program is what `run` says. Books, error and line number
are all in it, and nothing is left for a lazy program to choose. Whenever a contract can be an
equation with a function that you can read, make it one.

## Types that remove work

The same definitions in AnTT look almost the same, so we show only the end of the file:

```antt
{{#include ../../code/rattle/ch21_till/specs/Lib.antt:run}}
```

The types are written in Rattle, and the specification imports them. The first two are those that you have
seen. The third has more to say:

```rattle
{{#include ../../code/rattle/ch21_till/src/lib.rt:day}}
```

There are three decisions in these lines, each from an earlier chapter:

**The drawer is counted twice.** `books` says whose the money is, and `cash` is what the drawer has to
hold. The ghost field says that the two agree (Chapter 9). One could compute `cash` from the
books when somebody asks. But then nothing would be compared with anything. This is the oldest idea in bookkeeping, and it
fits into one line.

**A day is its books.** The `Model` says how a proof sees a `Day` (Chapter 7). All contracts talk
about books, and none mentions the cash, because the ghost field has already said everything about it.

**A day cannot be dropped.** There is no `Drop` in front of `Day`. So it is linear, and sentence 8 is done
(Chapter 10). TPO, Chapter 25, has such types with states for Rust, and has to add that a value may always be left
lying around. Here it may not.

### What a choice is worth

How much work does such a field save? One can measure it. We take the ghost field out, change nothing else, and
ask for the proof again. Without the field nothing is open. When it is gone, ten goals are open. One of them wants to
know why `self.cash -= cents` cannot go below zero, and the honest answer is that nobody knows any more. With the
field, the checker finds the answer by itself: a refund is at most what we have earned, and that is a part of the cash.

It works in the other direction as well. The code checks for overflow once, with `checked_add` for the
cash. The addition `self.books.earned += cents` in the next line has no check, and it is accepted. What we
earned is never more than what is there.

## The code

![The till, and what is proved of it](../images/ch21-core.svg)

The core does no IO. It is a library, and it is `#[total]` throughout: it ends, and it does not panic. Entering
an event is the largest function:

```rattle
{{#include ../../code/rattle/ch21_till/src/lib.rt:methods}}
```

`enter` has the three clauses of a function that may refuse. If it says yes, the books have changed as `apply` says.
If it says no, `apply` says no too, and nothing has changed. The last one is the second half of sentence 5, which is
easily forgotten.

A day is a loop around it:

```rattle
{{#include ../../code/rattle/ch21_till/src/lib.rt:whole_day}}
```

The first clause is the equation. The second is sentence 6 in the owner's words: what came in is what is there, plus what went
out. It follows from the first, so for a caller it adds nothing. It is there for two other reasons. Somebody who does not read
`run` can read it. And it keeps our test of the specification in the code. If a new event is entered in `apply` and forgotten in `paid_out`,
this clause will not be proved.

Look at `let _ = day.close();`. If you leave it out, the compiler says that "a value that can't be dropped is lost
here". It has a point. A day that ends with a wrong line has to be closed as well. There is money in the drawer.

### The edge

The rest is `main` and its helpers. They read lines, call the core, and print:

```rattle
{{#include ../../code/rattle/ch21_day/src/main.rt:read}}
```

```rattle
{{#include ../../code/rattle/ch21_day/src/main.rt:main}}
```

`event` has no contract. It could have one, and in a larger project the reader of an input format deserves one. That would
be a grammar, and Chapter 19 began with the grammar of a compiler that was slightly wrong. We leave it to tests, and say so.

This is the shape that you have seen in every chapter since the first, and it has a name in the world of functional
programming: a functional core with an imperative shell. Proof gives it one more reason. What talks to the world is hard to specify and easy to try.
What computes is easy to specify and hard to try, since it has too many inputs. So they should not be in one function.

## The goals

Now we ask what is left to prove. For the core, `check.sh goals` prints 38 goals. The names tell their kind:

| Kind | How many | Example |
|---|---:|---|
| arithmetic that must fit | 8 | `overflow_sub-cash` |
| the ghost field of a new or changed `Day` | 2 | `invariant_of-self` |
| the loop: it begins, goes on and ends | 4 | `loop-i-preserved` |
| a clause at each place where a function returns | 24 | `returns-clause-books` |

That sounds like a lot, and nearly all of it is answered by the default tactic. But it needs the loop's invariant,
which nobody can guess for us. Our first one was this:

```antt
{{#include ../../code/rattle/refused/ch21_first_invariant/proofs/Invariants.antt:invariant}}
```

In words: if we go on from here with what is left, from this line on, we get what the whole day gives. This is
the standard invariant for a function that is specified by recursion (Chapter 11). Two goals stayed open. One was
that the invariant is preserved. The other is easier to read:

```text
{{#include ../../code/rattle/output/ch21_first_invariant.txt:27:27}}
```

Does the number of the line, plus one, fit into a `usize`? Of course it does, since there cannot be so many events. But the
number comes from `enumerate`, and its specification has a comment: "A sum that is too large for a `usize` may
have wrapped around". Rust's documentation of `enumerate` has the same warning. So we have to say why this number is
small: it belongs to a slice.

```antt
{{#include ../../code/rattle/ch21_till/proofs/Invariants.antt:invariant}}
```

The lines that are done and the lines that are left make up the day. With this, 37 of the 38 goals are answered, and nobody
has written a proof.

### The last one

The one that is left is the law. A search cannot find it, because it needs an induction. We
have done it once, in Lean. In AnTT it begins with the same lemma:

```antt
{{#include ../../code/rattle/ch21_till/proofs/Lib.antt:one_event}}
```

Five cases, and the same answer five times. Then comes the statement for a whole list, by induction, and one line that
gives it to the default tactic:

```antt
{{#include ../../code/rattle/ch21_till/proofs/Lib.antt:law}}
```

```antt
{{#include ../../code/rattle/ch21_till/proofs/Lib.antt:38:38}}
```

The proof between the two has ten lines, and you can read them in the repository if you like. That is optional, and this is
the difference between them and everything else in this chapter.

Is there an order in which to work through such a list? Ours is this:

1. **Read the counterexamples first.** If a goal is false, everything else can wait. Fix the code, or the statement.
2. **Then arithmetic.** These goals are short, and each one tells you a fact that is missing in an invariant or in
   a ghost field.
3. **Then the invariants:** first that they hold at the beginning, then that they are preserved.
4. **The clauses last.** If the invariants are right, most of them follow.
5. **What is still open is mathematics.** Make it a lemma about specifications, without a program in it. It can be proved anywhere,
   and an agent does not need to know the program for it.

## Trying to break it

The verdict is green. Chapter 19 says what to do now: write wrong programs. Ours are a file with ten lines, and
each line has a text of the program and what to put in its place. This is one of them:

```text
{{#include ../../code/rattle/ch21_till/mutants.txt:3:3}}
```

A short script makes a copy for each, asks for its proof, and prints what refused it. It takes about 20 seconds
on our machine, since the core is small:

```text
{{#include ../../code/rattle/output/ch21_mutants.txt}}
```

Every wrong amount is refused, and usually by a goal that names the mistake. If a voucher can be used
again, the ghost field no longer adds up. If lines are counted from 0, the equation fails. The ninth line is the measurement from above.

The last one survives. We gave `Day` a `Drop`, and nobody minds. Sentence 8 is gone, and all proofs are as good as before.

This is not a fault of the checker. No clause of a contract speaks about it, because sentence 8 is said by a type, and we have changed
the type. So **the types belong to the statement**. When you put a statement out of an agent's reach, as in
Chapter 20, the contracts are not enough. The declarations go with them: `Event`, `Books`, what `Day` derives and what it does not, and its
`Model`, which decides what every clause about a day means.

## The verdict, on one page

The program runs. This is the day, and what the till says about it:

```text
{{#include ../../code/rattle/ch21_day/input.txt}}
```

```text
{{#include ../../code/rattle/output/ch21_day.txt}}
```

If somebody redeems more than there is, it names the line:

```text
{{#include ../../code/rattle/output/ch21_wrong_day.txt:2:3}}
```

And now the most useful part of this chapter, which has no code in it. "Verified" is a word that people hear as "perfect".
So a verified program should come with a page that says what was verified. Here is ours.

> **The till, 27 December 2026**
>
> **What is proved.** For every list of events, however long:
>
> - The books at the end are those that the specification gives, a file of 58 lines. If a line cannot be, the program names the
>   first such line.
> - The money in the drawer is what came in less what went out. No cent is lost, and none is invented.
> - No refund is larger than what we have earned, and no voucher pays more than was sold.
> - The shares of the tips add up to the tips, and no two differ by more than a cent.
> - The core always ends. It does not panic, no number overflows, and every day that is opened is closed or handed to the caller.
>
> **What this rests on.** Rattle at commit `3237c14`: its proof checker, its description of Rattle's meaning, of the
> x86-64 processor and of the calls to Linux. The processor itself, and the operating system. We used no axioms of our own. The steps of the check were run with a
> script of this book and not with Rattle's own build.
>
> **What was only tested.** Reading a line of text, and printing. Two days were tried, one of which has a mistake. The proof
> would not notice if the program printed the tips under "earned".
>
> **What is not covered.** Whether the events are what happened at the tables. Whether a refund belongs to a sale: the
> till pays back 20 euros for a dish of 5, if the day has earned 20. A power cut in the evening, since a
> day is only in memory. Speed. Who may see the file.

The last paragraph contains a decision that we saw only when we wrote the page. A refund is compared with
the whole day and not with its sale. For a small restaurant that may be fine. But the owner should decide it, and the page puts it before
them in a sentence that they can read.

Nothing in this page needs a proof assistant. You can write one tomorrow for a program that has only tests. The first
paragraph will be shorter, and the last one will be just as useful.

## The same in Rust

`code/rust/examples/ch21_till.rs` is the same till in Rust. It has the same types, and the functions are hardly
different. `checked_sub` does the comparison and the subtraction in one step. What is different are the guarantees:

| | Rattle | Rust |
|---|---|---|
| the drawer adds up | a ghost field, for every day | `debug_assert_eq!`, for the days that were tried |
| a day has to be closed | an error | `#[must_use]`, a warning, and only in some places |
| no cent is lost | a clause | a test with an example |
| overflow | a goal at each `+` | a panic in debug builds, or `checked_add` where one thinks of it |
| lines | 121 of core, 58 of edge, 58 of specification, 55 of proof | 145 with edge and tests |

The Rust version is a good program, and for many tills it would be good enough. The point of
the comparison is another one. Most of what makes the Rattle version longer is text that somebody has to have thought anyway: what
may happen, and what must be true. In Rust, this text is in a colleague's head.

## Common confusions

**"The core is proved, so the program is correct."** The core does what its specification says. The page above has four paragraphs
because each of the other three can go wrong.

**"No cent is lost: that is the specification."** It is a law, and a weak one. A till that refuses every day obeys it. The equation
with `run` is what the program has to do, and the law tests the equation.

**"38 goals are 38 proofs."** They are 38 questions. Somebody has to answer one of them.

**"All mutants are refused, so the statement is complete."** Nine of ten were refused, and the tenth showed us that the statement is
larger than we had thought. The list is as good as your imagination.

**"This is a lot of work for a till."** For this till, yes. But look at which part was work: the nine sentences, the law and the page. You
owe these to the owner in any language.

## Summary

- Number the requirements, and say for each where it becomes formal. The rest is a list, too, and it belongs to the result.
- Try out the statement before there is a program. Lean can do that, and any language that computes.
- A law is a second way to say what you want. It is the best test of a specification. Ours found a refund that took other people's
  money.
- If a contract can be an equation with a function that you can read, make it one. A list of clauses leaves gaps for a
  lazy program.
- Ghost fields and linear types remove goals. You can measure it by taking them away.
- Keep the core free of IO and prove it. Keep the edge thin and test it.
- Work on false goals first, then on arithmetic, invariants and clauses. What is left is a lemma about the specification.
- The types are part of the statement. Protect them like the contracts.
- Write the page: what is proved, what it rests on, what was only tested, what is not covered.

## Exercises

1. The owner wants another event: somebody takes money out of the drawer to buy milk. Add `Expense(u32)` to
   `ch21_till`, and let the checker lead you: change the type, ask for the proof, and do what it says. How often does it ask
   for a line? Which place does it not ask about, and what finds the mistake there?
   *Hint:* look for a `_` in the specification.
2. Add three mutants to `mutants.txt` and predict what refuses each. At least one should change `whole_day`.
   *Hint:* `if !day.enter(event) {` can become a program that enters nothing after the first mistake and goes on.
3. In Lean, prove that a till that refuses every day obeys `NoCentLost`. What does this say about laws as contracts?
   *Hint:* one line. A hypothesis says that `none` is `some`.
4. The owner has read the page, and wants a refund to belong to a sale. Write the new sentence 3, and list which
   definitions, types and clauses change. Does the law change?
   *Hint:* what does a `Refund` have to know that it does not know now?
5. The proof does not notice if `main` prints the tips under "earned". What would a contract have to say so that it does? What
   would it have to say about `event`?
   *Hint:* Chapter 13 has clauses about what a program writes. For `event`, think of the function that writes a line.
6. Write the page for a program of your own that has no proofs. Give it to somebody who uses the program, and ask what surprised
   them.
   *Hint:* begin with the last paragraph.
