<!-- verified: rattle 3237c14 -->
# Concurrency, Effects and IO

"Fearless concurrency" is Rust's best known promise, and it is precise: no data races. Two threads
may still wait for each other forever. They may still lose an update, if each of them reads,
computes and writes under its own short lock. Such a program is free of races, and wrong, perhaps
on one run in a hundred thousand.

This is where testing is weakest. A test runs one schedule, or a few, and the scheduler picks
them. Two threads that take fifty steps each can be interleaved in about $10^{29}$ ways. A proof
speaks about all of them, and it manages that by never mentioning a schedule. To make this
possible it has to answer a question that Chapter 7 left open. If a clause sees nothing inside a
lock, because everybody may change what is there, what can one say about it at all?

The second half of the chapter is about another kind of company, the world outside of the program.
A program prints, reads and waits for the network. What a function does there is not in its
result, and in most languages it is not in its signature either.

**In this chapter you will learn:**

- which mistakes with threads safe Rust excludes, and which it does not
- how a lock guards a statement, and not only a value
- how two threads prove a total that neither of them knows
- how numbers on locks exclude that everybody waits
- how effects appear in signatures and contracts
- how to state what a program writes, also if it never ends

## What the borrow checker does not promise

Here are two pieces of safe Rust. In the first, a till moves a bank note from one drawer to
another, and each drawer has a lock:

```rust
{{#include ../../code/rust/examples/ch13_waiting.rs:waiting}}
```

One thread moves a note from the bar to the hall, and at the same moment another moves one from
the hall to the bar. Each takes its first lock, and waits for the one that the other is holding.
(The barrier makes sure that they meet. Without it, the program would go well most of the time,
which is worse.)

```text
{{#include ../../code/rust/output/ch13_waiting.txt}}
```

The second counts guests. Every access to the number is under the lock:

```rust
{{#include ../../code/rust/examples/ch13_lost.rs:enter}}
```

```text
{{#include ../../code/rust/output/ch13_lost.txt}}
```

Between the reading and the writing the lock was free. Both threads read 0, and both wrote 1. No
data race has taken place, in the sense in which Rust uses the word. The number is simply wrong.

How likely is that? In Lean we can list the schedules. Each of the two threads takes two steps,
reading and writing:

```lean
{{#include ../../code/lean/Book/Ch13/Schedules.lean:schedules}}
```

```lean
{{#include ../../code/lean/Book/Ch13/Schedules.lean:lost}}
```

There are six orders, and in four of them a guest is lost. On a real machine these four are rare,
because the two steps are so close together. That is why the mistake survives the tests. And the
list grows quickly: eight steps on each side give 12,870 orders. Nobody checks all schedules by
listing them.

## A lock guards a statement

In Rust, `Mutex<T>` guards a `T`. Whoever holds the lock may read and write it. Now recall
Chapter 9. In Rattle a type can have an invariant, a statement that is true whenever somebody else
can look. Put the two together:

```rattle
{{#include ../../code/rattle/ch13_drawer/src/lib.rt:type}}
```

```rattle
{{#include ../../code/rattle/ch13_drawer/src/lib.rt:use}}
```

`is_balanced` takes the lock, compares two numbers and promises that the answer is `true`. No
matter how many threads are selling at this moment, and no matter in which order. The proof has
one step: whoever gets the lock gets a `Drawer`, and every `Drawer` is balanced.

This is the whole principle. *The lock guards the value together with its statement.* Whoever
takes the lock may assume the statement. Whoever gives it back must have restored it. In between
it may be false, and nobody notices, since nobody else can get in. The word "invariant" means the
same as for a loop. There it was true at every arrival, here it is true whenever the lock is free,
and in both cases you may break it in the middle.

How long is "in between"? The line `let drawer = &mut *guard;` in `sell` is not there for style.
If the two assignments go through the guard one by one, each of them is a borrow of its own, and
after the first one the drawer is whole again, with cash that is not booked:

```text
{{#include ../../code/rattle/output/ch13_drawer_refused.txt:15:16}}
```

With one borrow for the whole change, the invariant is asked for once, at its end.

### How a lock is proved

Who proves that the lock works? In Rust, the standard library contains `unsafe` code for it, and
one trusts the authors. In Rattle the same code has a proof in separation logic. Its idea can be
told without a formula.

Chapter 12 said that memory belongs to somebody. The contents of a mutex belong to nobody in
particular, so the logic has a third kind of property next to "mine" and "yours": property of the
lock. While the word that says "free" stands in memory, the value and its invariant belong to that
word. A thread changes the word from "free" to "taken" in one step that nobody can interrupt. With
this step the value passes into its hands. When it writes "free" again, it has to hand the value
back, in order. Iris calls such an agreement an invariant as well, and it is the third use of the
word in this book.

You will write such a proof only if you write a lock. For everybody else, the result is what you
saw above.

### What it does not tell you

Try the count of guests with nothing but a number under the lock:

```rattle
{{#include ../../code/rattle/refused/ch13_gap/src/lib.rt:gap}}
```

This program is right, and Rattle refuses it:

```text
{{#include ../../code/rattle/output/ch13_gap.txt:13:13}}
{{#include ../../code/rattle/output/ch13_gap.txt:37:37}}
```

A `u32` has no invariant, so whoever takes the lock learns nothing. The number could be
4,294,967,295, and then one more overflows. In the end it could be 3. The compiler's
counterexample says exactly that: both threads found a 0 and wrote a 1, and the result was 3.

What invariant would help? "The number is 2" is false at the beginning. "The number is at most 2"
is true and does not say enough. What a thread knows is that *it* has added one. This knowledge is
lost at the moment at which it gives back the lock, because from then on the number may be
anything again. We need something that a thread can take with it.

## Slips of paper

Two doors lead into the restaurant. At each one somebody counts the guests, and the total stands
on a board in the middle. How can they be sure of the total, if both of them change it all the
time?

Give each a slip of paper. Whoever lets in a guest adds one to the board, and also to their own
slip. The agreement about the board is now: *the number on the board is the sum of the two slips.*
Nobody else can write on my slip. So I know what is on it, at any time, also when I am not at the
board. In the evening the two slips are put next to each other, and the total is no surprise.

One thing is missing. The agreement under the lock speaks about my slip, which is in my pocket.
The lock's owner of the moment has to be able to check it. So every slip has a counterpart that
stays at the board, and the two are always the same, because each can only be changed together
with the other.

![Two slips and their counterparts under the lock](../images/ch13-slips.svg)

These slips do not exist when the program runs. They are ghosts, like the ones in Chapter 9, but
of a new kind. They can be *owned*. A slip is in one place only, like a voucher. That makes it
possible for a thread to know something about shared data.

### In Rattle

Rattle's library has the slips. They are called `Half`, since a slip and its counterpart are two
halves of one number. A half takes no memory, and its functions do nothing at run time. This
stands under the lock:

```rattle
{{#include ../../code/rattle/ch13_doors/src/main.rt:evening}}
```

`count left` is the number on the left counterpart. `not_too_many` is there because `guests` is a
`u32`, and without a limit the sum could overflow. You know this from loops: the bound is the part
that one forgets.

Each half has a `name`, so that nobody can use the slip of another evening. The names never
change, and this is stated once:

```rattle
{{#include ../../code/rattle/ch13_doors/src/main.rt:key}}
```

A `KeyedMutex` is a lock for a value of which some part, the key, is fixed. For whoever has not
got the lock, the contents remain unknown, but the key is known. Now a guest comes in at the left
door:

```rattle
{{#include ../../code/rattle/ch13_doors/src/main.rt:enter}}
```

Read the contract from the outside. It says that my slip has one more on it, and nothing about the
total, since no one could promise anything about that. Inside, `slip.advance(&mut evening.left)`
adds one to my slip and to its counterpart. It is the only way to change either.
`evening.guests += 1` then restores the agreement. The lines of clauses in the closure say the
same things for the moment when the lock is held.

The rest is a loop with an invariant from Chapter 11, `count now.slip ≡ now.done`, and a function
`total` that compares both slips with their counterparts and returns the number on the board. Then
two threads start:

```rattle
{{#include ../../code/rattle/ch13_doors/src/main.rt:join}}
```

```text
{{#include ../../code/rattle/output/ch13_doors.txt:1:2}}
```

The contract says 100, for all schedules. (`thread::join` runs two closures, one of them on a new
thread, and waits for both.) There is no `unsafe` in this crate and no proof by hand. Its
`proofs/` hold two loop invariants and one line that says that comparing does not change a number.

And the lost update? Let us do in Rattle what the Rust program did, read under one lock and write
under another:

```rattle
{{#include ../../code/rattle/refused/ch13_two_steps/src/lib.rt:steps}}
```

```text
{{#include ../../code/rattle/output/ch13_two_steps.txt:13:14}}
```

The number that we write is the old one plus one, and the board has to show the sum of the two
counterparts. Nothing connects these, since somebody may have come in through the other door. This
is the mistake, described by the goal, without any schedule having been run.

### Why this works for every schedule

In Lean, the argument fits on half a page. This time a step of a thread adds to the board and to
the slip at once:

```lean
{{#include ../../code/lean/Book/Ch13/Schedules.lean:slips}}
```

The proof is an induction over the schedule, and it uses nothing about it. Each step keeps the
agreement, whoever takes it, so any number of steps in any order does. It is the proof of a loop
invariant, where the loop is the scheduler. That is why proofs scale here and tests do not.

### Without a lock

The same slips work for a number in an atomic variable, which is changed in one step with
`fetch_add`. The upstream program `counter` does both at once, with fifty additions on each of two
threads, for a lock and for an atomic. For atomics one has to go down to separation logic, and its
proofs take almost a thousand lines.

With atomics comes the question of what one thread sees of another's writes, and in which order.
Processors and compilers are allowed to change more than one expects, and `Relaxed`, `Acquire` and
`SeqCst` say how much. In Rattle, a `Relaxed` atomic acts as an acquire or a release, which is
stronger than Rust's. On x86-64, the only target, this costs nothing. If you carry a proved
program over to Rust, do not carry over its `Relaxed`.

## No thread waits forever

Now for the two drawers. The cure is old and simple. Put a number on each lock, and take locks
only from the highest to the lowest. If thread A holds 1 and waits for 0, then whoever holds 0
waits, if at all, for something below 0, and there is nothing. More generally, in a circle of
waiting threads, each would wait for a number below the one before, and at the end of the circle
there would be a number smaller than itself.

In Lean:

```lean
{{#include ../../code/lean/Book/Ch13/Schedules.lean:levels}}
```

It is the argument of Chapter 11 again. The level is a measure. "Everybody waits for
somebody" is a loop without an end, and a number that gets smaller excludes it.

In Rattle a `Mutex<T, Leveled>` may have a level, and taking it can be total:

```rattle
{{#include ../../code/rattle/ch13_levels/src/main.rt:note}}
```

`lock_limit` belongs to the call. It says which locks the thread may still take, and `total_if`
reads: this ends if a lock of level 1 is still allowed. When `bar.lock()` returns, the limit has
fallen, and only locks below the bar's are left. The levels themselves are ghosts. They are given
in `proofs/Invariants.antt` and do not exist at run time:

```antt
{{#include ../../code/rattle/ch13_levels/proofs/Invariants.antt:levels}}
```

The way back must take the same order, although it moves the note in the other direction. If it
begins with the drawer that it takes from, as the Rust program did, then this is the answer:

```text
{{#include ../../code/rattle/output/ch13_levels_refused.txt:11:12}}
```

There is a second way to make others wait forever: never give the lock back. In Rust,
`mem::forget(guard)` is safe. Here, a thread that takes a lock with a level goes into *debt*, and
only `unlock` or the end of the guard's life pays it:

```text
{{#include ../../code/rattle/output/ch13_levels_refused.txt:41:42}}
```

So what is proved? If `main` is `#[total]`, the whole program ends, whatever the scheduler does,
and that includes that nobody waits forever. There is one assumption, called fairness: a thread
that could run is not passed over forever. There is also a price. A total `main` may not read or
print, since a system call can block. A program like ours can only tell us its result by its exit
status, `7`. For all other programs, levels are still checked where you use them, and the verdict
about the whole does not mention them.

You can use the discipline without the proof. In a Rust project, write the order of the locks down
in one place, or give them types so that the lower one can only be taken with the guard of the
higher one in your hands.

### Tasks that are dropped

`async` code has one more way to go wrong. A future that is dropped before it is ready simply
stops at its last `await`, and what it has done by then stays done. In Rust this is written in the
documentation of some functions, as "cancel safe". In Rattle it is a clause of the contract.
`canceled { next.new ≡ next.old }` says that a dropped `take_ticket` has taken no ticket. The
upstream program `cancel` shows it. The proofs have the shape that you know: at each `await` there
is something that must be true.

## Effects as permissions

What can you say about this function?

```rust,ignore
fn total(price: u32, tip: u32) -> u32
```

In Rust, only that it takes two numbers and returns one. It may also write a log, open a file, ask
a server for the rate of the day, and end the program. The signature is silent about it. TPO,
Chapter 20, compared this with Lean, where a function that does such things has the type `IO α`,
and a function without `IO` in its type does not do them. (Debugging aids such as `dbg_trace` are
the exception.)

Rattle takes the side of Lean, in the clothes of Rust. A function without a mark is **confined**.
It may compute, use memory, panic and run forever, and it does no input or output of its own. For
more, it needs the mark `#[unconfined]`, and whoever calls it needs the mark too:

```rattle
{{#include ../../code/rattle/refused/ch13_quiet/src/lib.rt:loud}}
```

```text
{{#include ../../code/rattle/output/ch13_quiet_refused.txt:1:2}}
```

Its contract is true. The sum is right. Still it does something that nobody has been told about.

| May this function … | Rust | Rattle | Lean 4 |
|---|---|---|---|
| read, print, use the network? | the signature does not say | only with `#[unconfined]` or a clause about `io` | only if the type has `IO` |
| panic? | does not say | yes, unless `#[never_panics]` | `panic!` prints a message and returns a default value |
| run forever? | does not say | yes, unless `#[total]` | only if marked `partial`, or with a `while` in a `do` block |

One hole is left on purpose. A function that is *given* a closure, or that drops a value with a
destructor, can cause what these do. The permission is then asked of whoever made the closure.

You can also go below the default and say what a function does *not* do:

```rattle
{{#include ../../code/rattle/ch13_quiet/src/lib.rt:limit}}
```

`no_effects` leaves only computing: no panic, no memory from the system, no threads. `copy` cannot
have this limit, because a `Vec` needs memory, so it excludes only the system calls that it makes
itself. The syntax is the one that Chapter 8 left aside, `spec` with a description of the run. A
crate can also set such limits for whole modules at once, in one file, `specs/Allows.antt`.

Why does this matter for code that a machine wrote? Because the question "does this parser open a
connection?" is one that you ask of a dependency or of a generated module, and in Rust you answer
it by reading all of it, with all that it calls. Here it is answered by the signature. It is also
a good place to be strict. An agent that wants to add a "helpful" log line has to change a mark
that you see in the diff.

> [!TIP]
> In ordinary Rust you can get a part of this. Do not let functions reach for the world. Hand it
> to them: a `&mut impl Write` for the output, a `&Clock` for the time. A function that gets
> neither can still cheat with `std::fs`, but a linter can find that. The crate `cap-std` does it
> for files and the network.

## What comes out

A function that prints has no interesting result. Its contract has to be about something else: the
list of the system calls that it has made. In Rattle this list is called the log, and there are
clauses for it. Here is a complete program that prints a price:

```rattle
{{#include ../../code/rattle/ch13_print/src/main.rt:main}}
```

```antt
{{#include ../../code/rattle/ch13_print/specs/Lib.antt:5:7}}
```

`always io` holds after every system call. `Own` says that the calls are this program's own, and
that they meet the claim. So, at every moment at which something has been written, it was one
call, on descriptor 1, with these four bytes. And as nothing else is allowed, this also says what
the program does not do. It opens no file, and it talks to nobody. The proof is two short lines.

### A program that never ends

`ensures` speaks about the end. For a server or a display there is none, and Chapter 8 said that
"if it returns" is then an empty promise. `always` is not. This is the board over the door:

```rattle
{{#include ../../code/rattle/ch13_board/src/lib.rt:board}}
```

```antt
{{#include ../../code/rattle/ch13_board/specs/Lib.antt:only}}
```

The result type `!` says that it never returns. The clause says that whatever has happened up to
now, it was only writing to standard output, and this stays true for as long as the program runs.
The loop has an invariant, the same sentence about the calls so far, and the step is a lemma: with
one more write, all calls are still writes.

A sentence of the form "at no moment has something bad happened" is called a **safety** property,
and `always` is made for these. "At some moment something good will happen" is a **liveness**
property. `#[total]` is one. For a program that talks to the world there is little that one can
promise of this kind, since the world may not answer.

The upstream program `cat` shows how far this goes. It copies its input to its output, and its
clause says that at every moment the output is a beginning of the input, and at most 4,096 bytes
behind. That excludes lost bytes, repeated bytes and bytes in the wrong order, on inputs that
never end. The usual way to get this wrong is to forget that `write` may take fewer bytes than it
was given.

### Where the contract ends

A contract about the log describes what the program *asks for*. That the bytes are on the disk
after `write` returns, that the terminal shows them, or that a printer has paper is the business
of others. Rattle's model says what the kernel may answer, and it is generous: a call may fail,
take less, or never return. Whatever you prove is true for all these answers. What happens after
the answer is not in the model, and so it is not in the theorem.

## Putting it together: what `main` claims

The verdict on a program is about `main`. All other contracts serve this one. So with an unknown
program, begin with the marks and clauses of `main`:

| `main` has | The verdict says |
|---|---|
| nothing | no undefined behavior, and no system call for input or output; it may panic, and it may run forever |
| `ensures { … }` | if it ends, its exit status fulfills this |
| `#[never_panics]` | it never panics |
| `#[total]` | it ends, and nobody waits forever, if no thread is passed over forever |
| `always io { … }` | this holds of its system calls, at every moment |
| `ensures io { … }` | this holds of all its calls when it has ended |
| `#[unconfined]` | no undefined behavior, and nothing about what it does |

The last line is the most important one. Every program in this book that uses `println!` has it.
"Verified" is then a statement about memory, and about the functions that `main` calls, but none
about what the program prints. For our two doors, it is proved that `count_guests` returns 100.
That `main` prints this number, and not another one, you have to see for yourself. It is one line,
and that is how it should be: a small shell that talks to the world, around a core with contracts.

## Common confusions

**"Rust has no data races, so my threads are correct."** They have no undefined behavior. Lost
updates and circles of waiting threads are logic, and Rust leaves the logic to you.

**"Everything is under the lock, so nothing can get lost."** What counts is what is under *one*
lock, from the reading to the writing.

**"The invariant of a lock must always be true."** It must be true whenever the lock is free.
Whoever holds it may break it.

**"Ghost slips cost time and memory."** They are gone before the program is compiled. They are
there so that a thread has something to know.

**"Levels prevent deadlocks at run time."** They do nothing at run time. They are a reason that is
checked once.

**"A verified program prints the right thing."** Only if `main` has a clause about `io`. With
`#[unconfined]`, nothing is claimed about the output.

**"`always` is stronger than `ensures`."** They are about different things: every moment and the
end. A program can print nothing wrong and still never get done.

## Summary

- Safe Rust excludes data races. It does not exclude deadlocks and lost updates, and tests see
  only a few of the schedules.
- A lock guards a value together with its invariant. Taking the lock gives you the statement, and
  giving it back obliges you to have restored it.
- What several threads achieve together is proved with ghost shares. Each thread owns its share,
  and the invariant says how the shares make up the whole.
- A proof about all schedules is an induction in which every step keeps the invariant, whoever
  takes it.
- Locks with levels that are taken only downward cannot lead to a circle. The level is a measure.
- In Rattle a function without a mark does no input or output. Limits can exclude more.
- `always io` speaks about the system calls so far, at every moment. It is the clause for programs
  that do not end.

## Exercises

1. Repair the two Rust programs of the first section. For the drawers, keep one function for both
   directions.
   *Hint:* the function may take the two locks in an order that has nothing to do with "from" and
   "to". The barriers have done their work and can go.
2. In Lean, write a `Whole.step` in which a thread reads and writes in one step, and check with
   `#guard` that all 252 schedules of five steps on each side give 10.
   *Hint:* `List.all`.
3. Remove `not_too_many` from `Evening`. Which goals fail, and in which functions? Could you save
   the program with a `u64`?
   *Hint:* what does the invariant say about the other door?
4. Let the left door admit 30 guests and the right door 70. Which clauses and invariants have to
   change, and why is it not enough to change the loops?
   *Hint:* begin with `not_too_many`.
5. Give both drawers the level 0, in `Invariants.antt` and in all clauses. Predict which goals
   fail. Why does it not help that both functions still take the locks in the same order?
   *Hint:* "below" is not "at most".
6. Let the board write its price to descriptor 2. Where is it refused? Then write down, in words,
   the weakest claim that allows both 1 and 2 and still says that no file is opened.
   *Hint:* the lemma `one_more` is about descriptor 1.
7. What may these functions do, according to their signatures alone? `fn a(x: u8) -> u8`,
   `#[total] fn b(x: u8) -> u8`, `#[unconfined] fn c(x: u8) -> u8`, `fn d<F: Fn()>(f: F)`.
   *Hint:* for `d`, ask who decided what `f` does.
