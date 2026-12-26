# Concurrency, Effects and IO

> [!NOTE]
> **Sketch, 26 December 2026.** Part III, its last chapter. Builds on Chapters 9 and 12.
> Teaches: what a proof about threads quantifies over, lock levels, shares of a counter,
> effects as permissions, contracts about system calls. Volatility: high. Checked against:
> Rattle `3237c14` (tests `counter`, `cat`, `cancel`). Plan: Section 5.

"Fearless concurrency" is Rust's best known promise, and it is precise: no data races. Two
threads may still wait for each other for ever. They may still lose an update, if each of
them reads, computes and writes under its own short lock. The program is free of races and
wrong, on one run in a hundred thousand.

This is where testing is weakest. A test runs one schedule, or a few, and the scheduler picks
them. A proof speaks of all schedules, since it never mentions one. To make that possible it
has to answer a question that Chapter 12 left open: if ownership is what lets me know a
value, what can I know about a value that everybody shares?

**In this chapter you will learn:**

- which concurrency bugs safe Rust excludes, and which it does not
- how a lock's contract is an invariant that everyone keeps
- how two threads prove the total of a counter that neither of them owns
- how numbered locks rule out deadlock
- what Rattle calls confined code, and how a function's effects appear in its contract
- how a contract describes output, and what lies beyond it

## What the borrow checker does not promise

Plan: three safe Rust programs: a deadlock with two mutexes, a lost update, a channel that
nobody closes. Run them (the first with a timeout in the harness).

## A lock guards a statement

Plan:

- `Mutex<T>` guards data in Rust. Here it guards the data *and its invariant*: whoever locks
  may assume it, whoever unlocks must prove it. It may be false in between, as in Chapter 9.
- From this alone you cannot prove that two threads add up to 200. Show the gap first: each
  thread knows that the count grew, and not by how much in total.

## Shares

Draft: Give each thread a slip of paper on which it keeps its own count, and make the lock's
invariant say that the shared count is the sum of the slips. Each thread owns its slip, so
nobody else can change it, and it always knows its own part exactly. At the end the slips are
collected, and the sum is no longer a guess. The slips do not exist in the executable. They
are ghost state, which is the idea that made logics such as Iris practical.

Plan:

- Read Rattle's `counter` in this light: `Tally`, `Part`, `Share`, `join`. Under a lock, then
  with an atomic.
- `Relaxed` is stronger here than in C++: Rattle's documentation says that it behaves like
  acquire or release. One paragraph on weak memory and why it is hard.

## No thread waits for ever

Plan:

- Levels: each `Mutex<T, Leveled>` has a number, and a thread takes locks from the highest to
  the lowest. A cycle of waiting threads would need a number smaller than itself.
- What Rattle proves: freedom from deadlock only for a total `main`, which does no IO.
- The same discipline in ordinary Rust, by convention or by types.

## Effects as permissions

Plan:

- Confined, `#[unconfined]`, `limited_to`. A function that prints says so. Compare Lean's `IO`
  (an effect is a value, TPO, Chapter 20), Haskell, and Rust, which says nothing.
- Why this matters for generated code: "may this function touch the network?" is answered by
  its signature. Capability arguments in ordinary Rust as the affordable version.

## Contracts about the outside

Plan:

- `requires io`, `always io`, `ensures io` over the log of system calls. The example `cat`:
  what was written is a prefix of what was read, at every moment.
- `always` is about programs that never end, for which `ensures` says nothing.
- The border: a contract describes the calls, not the disk.

## Examples

| File | Harness mode | Shows |
|---|---|---|
| `code/rust/examples/ch13_deadlock.rs`, `ch13_lost_update.rs` | rust | safe and wrong |
| `code/lean/Book/Ch13/Shares.lean` | lean | the slips as an algebra |
| `code/rattle/ch13_two_tills` | rattle, run | two tills, one total |
| `code/rattle/ch13_receipt_out` | rattle, run | output with a contract |

> [!IMPORTANT]
> **Open questions.**
>
> - `join` that has to end is proved by hand at the pin; is there a small example that is not?
> - Whether the two tills can reuse the counter's ghost types from a library, or whether the
>   crate must define them.
> - `async` and cancellation are left out of this plan. One section, or Appendix B?
