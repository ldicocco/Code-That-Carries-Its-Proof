<!-- verified: rattle 3237c14 -->
# One Theorem, Three Ways

Comparisons of languages are easy to write and hard to trust, because the author chooses the
examples. This one has been in front of you since the first chapter. Split a bill of `total` cents
among `guests`, so that nothing is lost and no two shares differ by more than a cent. We state it
and prove it in Lean, in AnTT, and as the contract of a Rattle function that fills a slice in
place.

You have seen the first proof. Chapters 4 and 15 borrowed pieces of the second, and Chapter 5
showed the header of the third and promised the rest. Here they stand next to each other. The
three say nearly the same, and most of this chapter is about the word "nearly". A sentence about
lists of natural numbers is one thing. A sentence about a loop that writes 32-bit numbers into
memory is another, even when both use the same definition of "fair".

There is a second reason to put them side by side. People who hear of verified code often ask how
much longer it takes and how much more there is to write. For one small function we can count.

**In this chapter you will learn:**

- how one statement looks in three notations, and which parts are only notation
- where each proof spends its lines, and how many of them a good tactic saves
- which eleven questions a compiler asks about a loop of four lines
- how an invariant connects a slice that is half written with a list from a theorem
- how a theorem about lists becomes a lemma about a program, without being proved again
- what happens in each system when the program is wrong
- how to choose between a proof about a model and a proof about the code

## The statement

In English there are three conditions. There is one share for each guest, the shares add up to the
total, and no share is more than one cent above another. Lean has them as a structure:

```lean
{{#include ../../code/lean/Book/Ch01/Split.lean:fair}}
```

AnTT has them as a record:

```antt
{{#include ../../code/antt/src/Ch16.antt:fair}}
```

And this is the function in Rattle, with its contract:

```rattle
{{#include ../../code/rattle/ch16_split/src/lib.rt:split_into}}
```

The Rattle version has no definition of its own. The `Fair` in its `ensures` *is* the record from
the AnTT file, brought in by a line at the top of the crate:

```rattle
{{#include ../../code/rattle/ch16_split/src/lib.rt:2:2}}
```

`ghost` marks what exists for proofs only and is gone from the executable. So the second and the
third column of the following table cannot drift apart, while the first and the second are kept
equal by us, who wrote them both.

| | Lean | AnTT | Rattle |
|---|---|---|---|
| one share each | `shares.length = guests` | `length shares ≡ guests` | the same field, for `guests` = `length shares.old` |
| nothing lost | `shares.sum = total` | `sum shares ≡ total` | the same field, for `shares.new` |
| nearly equal | `∀ a ∈ shares, ∀ b ∈ shares, a ≤ b + 1` | `(a b : ℕ) → Mem a shares → Mem b shares → a ≤ b + 1` | the same field |
| somebody is there | `0 < guests` | `0 < guests` | `requires some` |
| not too many | | | `requires few` |
| it ends, without a panic | | | `#[total]` |

### What is only notation

`=` and `≡` are different things underneath. The second is a path, as Chapter 6 explained. For
natural numbers and lists of them this makes no difference that you would notice, since two proofs
of the same equation are equal in both systems. Lean writes "for all" as `∀` and AnTT as the type
of a function, and Lean accepts that notation as well. Lean's `Fair` is a `Prop` and AnTT's lives
in `Type 0`, because AnTT has no separate universe for propositions. It is still a proposition in
the sense of Chapter 3, as each of its fields is one.

If you can read one of the two, you can read the other. This is worth a moment, because it is the
part that a person has to read. A reviewer who has learned to judge one of these records has not
learned a tool. They have learned to judge a statement.

### What is not only notation

The last two rows of the table are empty for Lean and AnTT. Their authors did not forget anything.
The questions cannot come up.

In Lean and AnTT `split` *returns* a list. There is no memory in which it could write to a wrong
place, no index, and nothing that a second party might see half finished. The numbers have no
upper end. And every function that Lean or AnTT accepts as a definition of this kind comes to an
end, or else it would not have been accepted.

A Rust programmer who reads `split_into` has other worries. Is `i` always inside the slice? Can
`share + 1` overflow? What does `as u32` do with a very long slice? Does the loop stop? Does the
function touch anything besides `shares`? To all of this the first two columns say nothing, and
they are right. The model is silent, because it is a model.

The contract does mention them, though you have to know where to look. `#[total]` promises that
every call returns, so there is no endless loop and no panic. The two `requires` say under which
conditions. Indices and overflows appear nowhere, because no contract could permit them to go
wrong: Rattle demands for *every* index and *every* `+` that they are in order, whether you
mention them or not. The last worry, about other memory, is answered by the signature. The
function gets one `&mut` and can reach nothing else, and Chapter 12 showed what turns this into a
theorem.

The words `old` and `new` need an explanation, too. `shares` is a `&mut [u32]`, and in a contract
it stands for a pair. `shares.old` is the list of the elements that it points to at the start of
the call, and `shares.new` is the list of those that it points to at the end. The elements are
natural numbers here. That each of them is below $2^{32}$ is a separate fact, which the compiler
keeps beside the list.

## In Lean

Here is Chapter 1's proof again. This time we read it for its cost:

```lean
{{#include ../../code/lean/Book/Ch01/Split.lean:theorem}}
```

There are sixteen lines after the statement. One says that a remainder is smaller than the
divisor. `constructor` opens the three fields. The count takes two lines and the difference three.
The other nine go to the sum. That is where the only multiplication in the problem is, and `omega`
does not multiply variables. So the `calc` block does by hand what you would do on paper.

We wrote that proof for a reader who is new to it, and it would be unfair to let it stand for what
Lean can do. Chapter 15 introduced `grind`. With it, the same theorem looks like this:

```lean
{{#include ../../code/lean/Book/Ch16/Ways.lean:by_grind}}
```

Three lines. `<;>` runs what follows on every goal that `constructor` leaves, and the list in
brackets names what `grind` may use: the definition of `split`, division with remainder, and the
sum of a repeated number. The line `have all` is a hint. Without it `grind` gives up on the sum.
There the difference $g - r$ is a factor in a product, and the subtraction of natural numbers,
which stops at 0, obeys few of the laws that one needs for products. Told that $r + (g - r) = g$,
`grind` gets through.

What does it cost to be this short? The proof no longer tells you why the sum is right. It does
tell you which three facts are enough, and that is often the better thing to know. There is a
difference in what it rests on, as well:

```lean
{{#include ../../code/lean/Book/Ch16/Ways.lean:axioms}}
```

Chapter 1's proof needed `propext` and `Quot.sound`. `grind` has added `Classical.choice`, the
axiom of choice. In Lean this is normal, and hardly anybody would call a theorem less certain for
it. AnTT draws the line elsewhere, as you will see in the table at the end.

## In AnTT

The function has the same two blocks as in Lean:

```antt
{{#include ../../code/antt/src/Ch16.antt:split}}
```

### The sum

The sum of a repeated number is a lemma that we prove by induction. The rest can be done by hand:

```antt
{{#include ../../code/antt/src/Ch16.antt:sum_by_hand}}
```

This is the `calc` block in AnTT's clothes. `∙` joins two equations, and `ap` applies a function
to both sides of one. Read the last five lines from top to bottom, with $r$ for the remainder and
$q$ for the quotient. The sum of two lists is the sum of the sums. Each block is a product. The
two products are $(r + (g - r))q + r$. Put $g$ for the bracket. What is left is the law of
division.

Or you list the facts and let `grind` arrange them:

```antt
{{#include ../../code/antt/src/Ch16.antt:sum_by_grind}}
```

It is nearly the same list as in Lean, where `grind` knows the sum of two lists by itself. AnTT's
`grind` did not need the hint. Do not make a ranking of this. On the next problem it may be the
other way around.

Which one should you keep? Chapter 15 gave the reason to prefer the second. When somebody puts the
two blocks in the other order, the chain breaks at its first link, and the list of facts does not
care. We keep the first in the file because you can learn from it.

### Who is in the list

The third field speaks about members, so we need to know what the members of `split total guests`
are:

```antt
{{#include ../../code/antt/src/Ch16.antt:members}}
```

Lean's library has the first of these lemmas as `List.mem_replicate`. We did not find it in AnTT's
and proved it. A library is a large part of what makes a system pleasant to work in, and Lean's is
older.

The second lemma says that every share is one of two amounts, and it says it with a strange "or".
The sign `∨₁` is the truncated one of Chapter 3. An ordinary `∨` in AnTT is a choice that a
program can look at. But `Mem a shares` only says that `a` is somewhere in the list and keeps the
place to itself. If we could compute from it in which of the two blocks `a` stands, the place
would be out. So we get an "or" that may be used for proving propositions and for nothing else.
`∥∥₁_map` works under that seal.

In Lean the question does not come up, since a proof of `a ∈ shares` lives in `Prop`, and all of
`Prop` is under such a seal. In AnTT you decide, type by type. Here somebody has decided for us
when they defined `Mem`, and the consequences reach into our proof. In the end it costs nothing,
because `a ≤ b + 1` is a proposition and `grind` can open the seal:

```antt
{{#include ../../code/antt/src/Ch16.antt:theorem}}
```

### What stays shut

Look for the word `unfolding` in the listings of this section. It stands under the lemmas about
`split`, and Lean had nothing of the kind. AnTT keeps definitions shut, and a proof that has to
look inside says so in its header.

Now look at `split_fair` once more. It has no such line. The theorem follows from three facts
about `split`, and what `split` looks like inside does not matter to it. If you replace the body
of `split` by another one, you know from the headers alone which proofs may break: the ones with
`unfolding split`. In Lean you would run the build to find out. For a file of this size that is
just as good. In a large library it helps to know beforehand, and there is less to check again.

## In Rattle

The function is the one that you would write in Rust. It has a loop, and with a loop comes the
question what is true in the middle.

But first, what does the compiler want to know at all? In the folder `code/rattle/`, the command
`./check.sh goals ch16_split` lists every goal of the crate, before any proof or tactic has been
tried:

```text
{{#include ../../code/rattle/output/ch16_split_goals.txt}}
```

(Records are cut short to `{ … }`. Appendix A says what you need to run this yourself.)

Eleven goals for a body of eight lines. Read them as a very careful reviewer's questions, each
with the line that it is about.

- **Two conversions.** Does the number of guests fit into a `u32`? Does the index?
- **Two divisions.** Is there somebody to divide by?
- **Two sums.** Does `share + 1` fit into a `u32`, and `i + 1` into a `usize`?
- **One index.** Is `i` inside the slice?
- **Three about the loop.** Is the invariant true at the start (`init`)? Does it survive one turn
  (`preserved`)? Does something get smaller (`smaller`), so that the loop ends?
- **One about the contract.** Is the split fair when the function returns?

Chapter 1's theorem corresponds to the last of them. The other ten are about the program.

Did you have an answer to the question about `share + 1`? Take a total of 4,294,967,295 cents and
one guest. The share is the largest `u32` that there is, and one more would overflow. It never
happens, because the `+ 1` is only computed for `i < extra`. Then the remainder is not 0, so there
are at least two guests, and so the share is at most half of the total. This is the kind of
argument that is in nobody's comments. The code is right, and few of us would have noticed that
there is something to be right about.

### Where memory and list meet

An invariant says what is true each time the loop comes around. For this loop you can say it in a
sentence. *The first `i` places hold what they should hold in the end, and the rest is untouched.*
In the crate it stands in a file of its own, `proofs/Invariants.antt`:

```antt
{{#include ../../code/rattle/ch16_split/proofs/Invariants.antt:invariant}}
```

`now` is a record of all variables at the head of the loop. `now.shares.old` needs care. A `&mut`
is a pair here, as in the contract, and its `old` is what it points to *at this moment*. What the
slice held when the function was called is `now.args.shares.old`, and we call it `before`. So the
equation reads as follows. What is in memory now equals the first `i` shares of `split`, followed
by what was in memory `before`, without its first `i` elements.

Take 1000 cents and three guests, after the first turn. `split 1000 3` is `[334, 333, 333]`. With
`i = 1` the invariant says that the slice holds `[334]` and then the two old numbers, whatever
they were. At `i = 0` it says that nothing has changed. At `i = 3` nothing old is left.

This line is the bridge of the whole chapter. On its left side is a slice in memory that is half
written. On its right side are `split`, `take` and `drop`, functions on lists from an AnTT file
that has never heard of memory. Nowhere in our proofs will there be an address or a pointer. The
compiler has dealt with that part already, on the strength of the borrow that the function was
given (Chapter 12).

The second field is the measure: the number of places that are still to be filled. It has to get
smaller with every turn, and since a natural number cannot do so forever, the loop ends.

### Nine that answer themselves

The file with the proofs, `proofs/Lib.antt`, names a tactic for all goals that have no proof of
their own:

```antt
{{#include ../../code/rattle/ch16_split/proofs/Lib.antt:9:9}}
```

`auto` is a set of lemmas from Rattle's library, and the tactic is `grind` with this set. It
closes nine of the eleven goals, among them the one about `share + 1`. We never wrote down the
argument about the two guests. The facts were at hand, and the tactic found it.

What is left can be seen with `./check.sh left ch16_split`. For each open goal the compiler prints
what is known at that point, and then the goal. Here is the end of what it knows when the loop is
over, and the second of the two goals:

```text
{{#include ../../code/rattle/output/ch16_split_left.txt:39:41}}
```

In words: the index has reached the length, and what the slice points to at the end is what the
loop has left there. Show that this is fair. The names on the left, `loop-i-test` and
`end-shares`, are what a proof uses to refer to these facts.

### Two that need us

**The loop keeps the invariant.** One turn writes the right share at place `i` and adds one to
`i`. We have to show that the list with this one element replaced equals the first `i + 1` shares
of `split`, followed by the rest of `before`:

```antt
{{#include ../../code/rattle/ch16_split/proofs/Lib.antt:preserved}}
```

`known` holds everything that the compiler printed. The idea is in the last two lines.
`ext_get_or` says that two lists are equal if they have the same length and the same element at
every place. `omega` does the lengths. For an arbitrary `place`, `grind` compares the elements
with the library's rules about reading from `take`, `drop`, `set` and `replicate`, which are
collected in the set `elements`. It has to look into `split`, and so there is an `unfolding` line.

It took us a while to get here. Our first version had three lemmas and a case distinction, 42
lines in all, and followed the loop step by step. Then we asked what the goal says, instead of
what the loop does. It says that two lists are equal.

**The end gives `Fair`.** At the end `i` is not smaller than the number of places. So `take`
returns all of `split`, `drop` returns nothing, and the slice holds `split total guests`:

```antt
{{#include ../../code/rattle/ch16_split/proofs/Lib.antt:returns}}
```

There it is, in the middle of the `grind` line: `split_fair`, the theorem of the previous section,
applied to our `total` and `guests`. The word `sum` does not occur in the crate's proofs. That no
cent is lost was shown once, for lists, by somebody who thought about numbers. The proof about the
program only says that the program computes that list.

![The theorem about lists is used by the proof about the loop. Yellow is what we had to invent.](../images/ch16-once.svg)

This division of labor is the most useful thing to take from this chapter, and it is independent
of Rattle. First write the function that you mean, on lists and natural numbers, without a thought
for speed. Prove about it what matters. Then show that the program computes the same. The first
part is mathematics and survives when the program is tuned. The second part is bookkeeping, and
tactics are good at that.

### Running it, and what we have checked

A second crate, `ch16_bill`, calls the function for 10.00 among three and 0.20 among six:

```text
{{#include ../../code/rattle/output/ch16_bill.txt}}
```

The first line is the *verdict* that Chapter 2 introduced. Nine theorems stand behind it. The crate `ch16_split` has one, checked by AnTT, and it relies on what the contracts of Rattle's
library say, for example that `shares.len()` returns the length. The seven crates of the library have
theirs. So has `ch16_bill`, whose `main` had to show that three guests are more than none and not too
many. The verdict joins them, and it is about the bytes of this executable.

It does not say that `[334, 333, 333]` appears on the screen. `main` prints, and a function that prints
has no `ensures`. What is proved is that `split_into` keeps its contract both times that it is called,
and that the contract allows no unfair split.

## When the program is wrong

A proof that goes through is only half of the experience. What do the three say to a program that
is wrong? We try it with three mistakes.

### The one that loses cents

`naive` gives everybody the quotient and forgets the remainder. In Lean, Chapter 1 *refuted* it:
the theorem `naive_unfair` says that `naive` is not fair, with one cent for two guests as the
reason. In AnTT we tried to prove its sum, with the same facts that were enough for `split`.
`grind` answers with values:

```text
{{#include ../../code/antt/messages/ch16_naive.txt:2:2}}
```

There are the two guests and the one cent again. A tactic that prints *possible* values has found
a counterexample (Chapter 15).

In Rattle we write the loop without the remainder and give it an invariant that is true. The first
`i` places hold the quotient, and the rest is untouched:

```antt
{{#include ../../code/rattle/refused/ch16_naive/proofs/Invariants.antt:invariant}}
```

Everything that concerns the machine goes through. The indices are fine, nothing overflows, the
loop ends and keeps its invariant. One goal stays open:

```text
{{#include ../../code/rattle/output/ch16_naive.txt:27:28}}
```

The compiler does not say that the goal is false. It says "if". In Chapter 2, where the cent was lost
in one line, the tactic printed the values with which it happens. Here there is a loop and a list in
between, and it has found none. What you get is the name `fair`, the line, and all that is known at
that place. Nobody can answer this
goal, since with one cent and two guests it is false. An agent that sees it can repair the
function, or it can change the clause `fair`. That is why the clause should be out of its reach
(Chapter 20).

### The one that is not fair

`last_pays` lets everybody pay the quotient, and the last guest pays whatever is left over. Unlike
`naive` it loses nothing. Here is Lean:

```lean
{{#include ../../code/lean/Book/Ch16/Ways.lean:last_pays}}
```

And AnTT:

```antt
{{#include ../../code/antt/src/Ch16.antt:last_pays}}
```

For 11 cents and three guests the shares are 3, 3 and 5. The sum is right for every bill, and we
can prove that. The claim that the split is fair is refuted by asking its third field about 5 and
3.

This is the practical reason to give a statement several parts with names. "Not fair" is a
verdict. "`exact` holds and `close` fails" is a diagnosis. In Rattle you can go one step further
and write one `ensures` for each part, and then the open goal carries the name of the part that
fails.

### The one that no model can see

Now take the good function, with all its proofs, and remove one line from the contract:
`requires few`, the limit on the number of guests. Lean and AnTT cannot even be asked about this
mistake, because in their version there is nothing to remove. Rattle has nine goals that a tactic
answers, and one of them is no longer among them:

```text
{{#include ../../code/rattle/output/ch16_no_limit.txt:16:17}}
```

`len` is the number of places in the slice. On a 64-bit machine a slice of `u32` can have $2^{32}$
of them, if you have 16 GiB to spare. In Rust, `as u32` would turn that number into 0 without a
word, and the next line would divide by it. Rattle asks for a proof that the conversion changes
nothing, there is none, and so the contract has to exclude such slices.

You may say that no restaurant has four billion guests, and you are right. But look at where the
mistake is. It is in the line that connects the program with the model, the line that says
"`guests` is the length of the list". The theorem about `split` was correct all along, in both
systems. It was about something else than the program.

## The bill for the bill

Here is what it costs.

| | Lean, as in Chapter 1 | Lean, with `grind` | AnTT | Rattle |
|---|---|---|---|---|
| lines of the function | 3 | the same | 4 | 11 |
| lines of statement | 6 | the same | 5 | 4, and `Fair` |
| lines of proof | 16 | 3 | 28 | 21, and the 28 for AnTT |
| time to check | 0.3 s | 0.3 s | 0.6 s | 4.5 s |
| axioms | 2 | 3 | none | none |
| speaks about | lists | lists | lists | a slice in memory, `u32` |

> [!NOTE]
> Lines are counted without comments, blank lines and imports. The times are for the whole
> command, measured on 26 December 2026 on an Apple M4 Pro. AnTT's count has the sum by `grind`.
> Lean ran on macOS. AnTT ran in a Linux container, also on arm64, and without its cache. The
> Rattle compiler is an x86-64 program that ran under Rosetta, with four threads. Its time is for
> the theorem of the crate and the types of its code. Before the first crate, the logic and the
> contracts of `core` are checked once, which took about a minute. The verdict about `ch16_bill` is
> not in this row. It also needs the proofs of Rattle's library, which took six minutes, once.

Do not add up the columns. The lines of an `omega` and those of a definition do not weigh the
same, the authors had seen the example before, and one function is not a sample. The numbers are
good for two observations.

**The mathematics costs more than the memory.** You may have expected the opposite. In the last
column, 28 of 49 lines of proof are about lists and numbers, and 21 connect them to the loop. Of
those 21, seven are the invariant. Not one is about overflow or about an index. The compiler and
its tactic have paid for these.

**The numbers depend on who writes.** From 16 to 3 lines in Lean, from 42 to 14 for the two
answers in Rattle, with the same statement each time. When you read that verified code needs so
many lines of proof for each line of code, ask when, by whom, and with which tactics.

### What you trust

The rows of the table do not show the most important difference. What has to be right, so that the
sentence "the till splits every bill fairly" is true?

With the **Lean** version, Lean's kernel and its axioms. Then the function `split` has to match
the program in the till, and no tool says so. A person has to compare them, or a test does (TPO,
Chapter 31), or a tool translates the one into the other (Chapter 17).

With the **AnTT** version, AnTT's kernel, which may use the processor's arithmetic for natural
numbers. The second kernel of Chapter 14 can check it again. The gap between `split` and the till
is as wide as in Lean.

With the **Rattle** version this gap is closed, and there are others. The contract has to mean
what you think, and you have to read `requires` as carefully as `ensures`. The compiler's front
end has to read the source as you do. A stack that is too small can still end the program. The model
of the processor and of Linux has to fit the real ones. Chapter 18 goes through the list, and
Appendix F has it as a table.

Trust has moved from "these two functions are the same", which nobody checks and which changes
with every commit, to a list of things that are the same for all programs.

### A model or the code?

With all this, when is a proof about a model enough?

**A model is enough when the idea is what you doubt.** An algorithm, a protocol, a rule for
rounding, a design that is still being discussed. A mistake there is a mistake in every
implementation. The model is short, you can change it in minutes, and Lean with its library is a
very good place for it. Many bugs die in the writing of the definition, before there is any proof.

**The code is needed when the mistake would be in the code.** Indices, conversions, buffers that
are used twice, locks. The model has none of these, and so it cannot be wrong about them. It is
also needed when the code changes often and by many hands. A model that was compared with the
program in January says little about the program in June.

**Often you want both**, and then the order is that of this chapter. Prove the idea about the
model, and prove about the code only that it follows the model. It does not have to be Rattle.
Chapter 17 does the same with Rust and Aeneas, and uses Chapter 1's theorem in Lean unchanged.

**And sometimes neither.** If a function has few inputs, try them all, as the search in Chapter 1
did up to 2.00. For those inputs that is a proof, and it takes a loop to write.

## Common confusions

**"The Rattle version proves the theorem again."** It uses it. The crate's proofs show that the
loop computes `split total guests`, and take from there that this list is fair.

**"The invariant is what is true after the loop."** It is true before each turn, also before the
first, when nothing has been done. What is true after the loop follows from the invariant together
with the fact that the condition has failed.

**"`shares.old` is always the value at the start."** In a contract it is. In an invariant,
`now.shares` is the reference as it is now, and its `old` is what it points to now. The start is
`now.args.shares.old`.

**"An open goal means that the program is wrong."** It means that nobody has given a proof. Two of
our goals were open for the right program, too. The difference shows only when you try to answer
them.

**"`requires few` makes the function safe for long slices."** It makes the *caller* responsible.
In Rattle a caller with a slice that may be longer does not compile. In a comment in Rust, the
same sentence would be a wish.

**"The shortest proof is the best one."** The three lines in Lean are the easiest to maintain. The
sixteen are the ones to read if you want to know why. For a machine, both end in a term.

## Summary

- `Fair` reads the same in Lean and AnTT, and Rattle's contract uses the AnTT record itself. The
  differences in notation are small, and a reader of one can judge the other.
- The model does not mention overflow, indices, memory or the end of the loop, because it has none
  of them. The compiler asks about all of them, in eleven goals for a function of eleven lines.
- A default tactic answers nine. The two that are left are the ones with an idea in them: the loop
  keeps its invariant, and at the end the invariant gives `Fair`.
- The invariant is the place where memory and mathematics meet. It says that the slice holds the
  first `i` shares of `split`, followed by what was there before.
- `split_fair` was proved once, about lists, and is used in the proof of the program as a lemma.
- A wrong program leaves an open goal with the name of the clause. Whether the goal is false, or
  only difficult, is for you to find out, and a tactic that prints values can help.
- Dropping the limit on the number of guests breaks the program and leaves the model's theorem
  intact. A mistake of this kind can only be found in the code.
- Use a model for an idea, a proof about the code for the code, and a model as the first half of
  the second.

## Exercises

1. The theorem `split_fair` has the hypothesis `0 < guests`. Which of the three fields need it?
   Prove the others in Lean without it, and give the counterexample for the one that does.
   *Hint:* Chapter 1 evaluated `split 3 0`. For the sum, treat `guests = 0` as a case of its own.
2. Replace `<` by `<=` in the condition of the loop. Write down which of the eleven goals will
   open, and then look with `check.sh prove`.
   *Hint:* there are two. One is about the last turn, and the other about what it does to the
   measure.
3. Prove in AnTT why `share + 1` does not overflow: from `total < 2 ^ 32`, `0 < guests` and
   `i < total % guests` follows `total / guests + 1 < 2 ^ 32`.
   *Hint:* two facts about division are enough for `grind`. You have seen both in the proof of the
   sum.
4. Replace the clause `fair` by
   `ensures exactly { shares.new ≡ split total (length shares.old) }`. What becomes shorter? Which
   of the two contracts would you rather give to an agent that is allowed to change the body, and
   which would you rather have as a caller?
   *Hint:* the proof no longer needs `split_fair`. Then think of exercise 5.
5. Let the last places pay the extra cent instead of the first. Which of these have to change: the
   contract, the body, the invariant, the theorem about the model, the two answers?
   *Hint:* write a function `split_last` in AnTT first. The two answers stay as they are, except
   for names.
6. Take a function that you maintain, and write its `Fair`: a few named conditions on its result,
   in words. Then mark for each past bug of the function whether a model would have shown it, or
   only the code.
   *Hint:* bugs in conversions, buffers and early returns are in the code. Bugs in "what about the
   empty case" are often in both.
