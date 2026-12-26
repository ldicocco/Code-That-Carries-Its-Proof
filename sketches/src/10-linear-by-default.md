# Linear by Default

> [!NOTE]
> **Sketch, 26 December 2026.** Opens Part III. Builds on Chapters 2 and 9. Teaches: linear,
> affine and unrestricted types, what `Drop` means when it is a permission, consuming by
> pattern, what linearity does not promise. Takes up again: TPO, Chapters 21 to 25.
> Volatility: medium. Checked against: Rattle `3237c14`, Rust 1.100.1. Plan: Section 5.

A guest pays with a voucher. The till takes the voucher, the voucher has to be marked as
used, and if somebody forgets, the guest can pay with it again next week. In Rust you would
make `Voucher` a type that is neither `Copy` nor `Clone`, so nobody can use it twice. That is
half of the wish. The other half, that somebody *must* use it, Rust cannot express. You can
write `#[must_use]`, which is a warning, and which `let _ =` silences.

TPO explained why. Rust's values may be used *at most* once: its type system is affine, it
drops contraction and keeps weakening. A linear system drops both, and every value is used
exactly once. TPO treated linear types as the road that Rust did not take. Rattle takes it:
a type that says nothing is linear, and being droppable is something that you ask for.

**In this chapter you will learn:**

- the two structural rules again, in the light of a compiler that enforces both
- why `Drop` in Rattle is a permission first and a destructor second
- how a value is consumed when it may not be dropped
- which protocols need "exactly once" and which are content with "at most once"
- what linearity does not promise, with a leak that is entirely legal
- why generic code changes when its type parameters may be linear

## At most once, exactly once

Plan:

- The table from TPO, Chapter 21 with one more column: Rust, Rattle, Lean's ordinary
  functions, and what Lean cannot say. `Copy`, `Drop`, neither.
- In Rust, `T` means "droppable" without saying so; in Rattle `fn ignore<T>(_: T)` is an
  error until the bound `T: Drop` is written. Two short crates, one refused.

## Using a voucher up

Draft: If a value may not go out of scope, there has to be some other end for it. In Rattle
the end is a pattern that names all of its fields. Taking the voucher apart is what consumes
it, and since only the module that owns the type can name private fields, only that module
can end it. So the module decides what "used" means, and it can attach a contract to the one
function that does it.

Plan:

- `Voucher`, `redeem(voucher, till)`, and the compiler's message when a path forgets it: the
  early return through `?` is the case that people get wrong.
- The message captured from the refused variant: `` `Linear` doesn't implement `Drop` ``.

## A transaction that must end

Plan:

- `Sale` with `commit(self)` and `cancel(self)`. In Rust the choice for a forgotten
  transaction is made at run time, by a destructor that rolls back silently. Here it is an
  error to forget.
- Compare the typestate version from TPO, Chapter 25: typestate says *what* you may do next,
  linearity says *that* you must.

## Containers of linear things

Plan:

- A `Vec` of tickets cannot be dropped either. `destroy_empty` with
  `requires { length self.items ≡ 0 }`: a destructor with a precondition, which is a sentence
  that Rust cannot say. From Rattle's test `linear`.
- What library functions cost: `mem::replace`, `Option::take`, `?` inside a loop.

## What linearity does not promise

Plan:

- A linear value can sit in a `static` or in an `Rc` cycle for ever. Linear means "not
  dropped silently", not "eventually consumed". For "eventually", see totality (Chapter 11)
  and Rattle's own note on it.
- Panics abort: no unwinding, so no destructor runs on the way out. What that simplifies in
  the logic, and what it means for a program that must clean up.

## Why this default

Plan: for code written by a machine, the compiler's question "what happens to this?" is worth
more than its silence. The cost, counted on a small program: how many `#[derive(Drop)]`.

## Examples

| File | Harness mode | Shows |
|---|---|---|
| `code/rust/examples/ch10_forgotten.rs` | rust | `#[must_use]` and its limits |
| `code/rattle/ch10_voucher`, `ch10_sale` | rattle, run | consuming by pattern |
| `code/rattle/refused/ch10_*` | rattle-fail, message | a lost voucher, a leak through `?` |
| `code/rattle/ch10_cycle` | rattle, run | the legal leak |

> [!IMPORTANT]
> **Open questions.**
>
> - Rust has open proposals for types that must be used (`Forget`, `Move`-style bounds, scoped
>   tasks). Give their status with a date, or leave them out.
> - How does `?` interact with a linear local in Rattle: which message appears?
> - Agree on names with Chapter 21, which uses the same `Voucher` and `Sale`.
