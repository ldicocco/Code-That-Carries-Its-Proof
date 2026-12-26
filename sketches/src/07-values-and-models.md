# Values and Their Models

> [!NOTE]
> **Sketch, 26 December 2026.** Part II, from types to programs. Builds on Chapters 2, 5
> and 6. Teaches: models, `x.now`, `x.old`, `x.new`, `impl Model`, what a model forgets.
> Takes up again: TPO, Chapters 26 and 32. Volatility: medium. Checked against: Rattle
> `3237c14` (guide, reference, `core`'s README). Plan: Section 5.

A `Vec<u32>` is three machine words and a block of memory somewhere else. A proof about
sorting has no use for any of that. It wants to say that the output is a permutation of the
input, and permutations are about lists. Between the three words and the list stands a
function that nobody runs: the one that says which list these words stand for.

Every method for verifying programs has this function, under one name or another:
abstraction function, representation relation, view, model. It is easy to overlook, because
a good one feels obvious. `u8` stands for a natural number, `Vec` for a list, `String` for a
list of characters. It deserves a chapter because all that you prove is about the model. What
the model leaves out, no contract can mention, and no proof will notice.

**In this chapter you will learn:**

- what a model is, and which models Rattle gives to the types you know
- how a contract speaks of a value that changes: before, now and after
- why `&mut T` needs two values and `&T` needs one
- how to choose the model of a type of your own, and what a bad choice looks like
- what the built-in models forget, from float payloads to the contents of a `Cell`
- the same idea in Lean, Verus and Creusot, so that you recognize it

## What does a byte stand for?

Plan:

- `u8` as ℕ with a bound, `i32` as ℤ, `bool`, tuples, enums. The bound is a fact that comes
  with the value, and it is the reason why `x + y` in a clause does not wrap: 200 + 100 is
  300 there. This single fact removes a whole class of mistakes in contracts, and adds one,
  truncated subtraction (Chapter 19).
- The table of models: type, model, what is forgotten.

## A reference in time

Draft: Ask what a function with a `&mut` parameter promises, and the answer has two times in
it. `push` promises that the vector afterward is the vector before with one more element.
Rattle names the two `self.old` and `self.new`.

```rattle,ignore
pub fn push(&mut self, value: T)
    ensures { self.new ≡ self.old ++ [ value ] }
```

`new` deserves a second look. It is not "the value when the function returns". It is the
value *when the borrow ends*, and for a function that hands the borrow on, that lies in the
future. `at_mut` returns a `&mut T` into the vector, and its contract says what the vector
will be, in terms of what the caller will have written there by the time the borrow is given
back.

Plan:

- Read the contract of `at_mut` from Rattle's own test library word by word:
  `self.new ≡ specs.set self.old index result.new`.
- The idea is known as a *prophecy*; its source (RustHorn, then RustHornBelt and Creusot), and
  why the borrow checker is what makes it sound: between the two times nobody else can look.
- `&T`: one value, `x.now`.
- Exercise that belongs in the text: write the contract of `mem::swap`.

## Models of your own

Plan:

- `impl Model for Till`: `ghost Value`, the function from fields to value. A till is seen as
  the amount in it, not as a map of coins.
- Two types with the same model and different code, `specs.contents` for both, and why
  clients do not notice (the same payoff as a trait, with behavior included).
- A model that is too poor: a receipt seen as its total can never be shown to list the
  right lines. A model that is too rich: every private field becomes a promise.

## What a model forgets

Plan:

- From Rattle's threat model: a clause sees nothing inside a `Cell`, `RefCell`, `Mutex` or
  atomic, so equality of two cells says nothing; capacity of a `Vec`; two NaNs.
- The general lesson: equality in a contract is equality of models.
- A verified function that is wrong in exactly the way its model cannot see.

## The same idea elsewhere

Plan: Verus's `View` and `@`, Creusot's `View` and `^` for the final value, Aeneas's
translation of `&mut` to a pair of functions, Lean's `structure` with an abstraction
function. A table; Chapter 17 runs them.

## Examples

| File | Harness mode | Shows |
|---|---|---|
| `code/rattle/ch07_till` | rattle, run | a type with a model |
| `code/rattle/ch07_two_receipts` | rattle, run | one model, two representations |
| `code/rattle/ch07_blind` | rattle, run | a wrong program that its model cannot see |
| `code/lean/Book/Ch07/Prophecy.lean` | lean | `set` and `at_mut` as pure functions |

> [!IMPORTANT]
> **Open questions.**
>
> - Which spelling of `impl Model` is current for a generic type.
> - Whether the prophecy account matches Rattle's own explanation of `.new`; quote its
>   documentation where it does.
> - Verify the history (RustHorn, ESOP 2020; RustHornBelt, PLDI 2022) before citing.
