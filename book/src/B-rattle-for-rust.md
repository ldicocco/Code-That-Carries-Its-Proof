<!-- verified: rattle 3237c14 -->
# Rattle for Rust Programmers

A summary of what differs, for looking things up while you read. The facts are from
Rattle's guide and reference at the book's pin. Chapters 2 and 7 to 13 explain them.

Nearly everything here has been tried in the book's crates. What stands here on the word of the
documentation alone is this: the two `bazel run` commands, the file `specs/Allows.antt`, how generics are
compiled, `mem::forget_linear`, the table about unsafe code, of which Chapter 12 only reads an example, and
the last section.

## Two dialects

| | Plain Rattle (`.rt`) | The Rust dialect (`.rs`, or `#![dialect(Rust)]`) |
|---|---|---|
| `a + b` overflows | you prove that it does not | panics |
| `a[i]` out of bounds | you prove that it is not | panics |
| `f64` result is NaN | you prove that it is not | allowed |
| a type without `Drop` | linear: must be consumed | affine, as in Rust |
| IO | only in `#[unconfined]` functions | generally allowed |
| the verdict without contracts | no undefined behavior | no undefined behavior |

The two can call each other. Ordinary Rust often gets its safety verdict in the second
dialect with no change at all: Chapter 2 builds an example of Chapter 1 as it is. The same line,
`total + tip`, is a goal in the first dialect and a check at run time in the second:

```rattle
{{#include ../../code/rattle/ch02_tip_rust/src/main.rs:3:9}}
```

```text
{{#include ../../code/rattle/output/ch02_tip_rust.txt}}
```

You cannot write a contract in a `.rs` file. To give one to a single function, move it to a `.rt` file
beside the others and declare it with `mod`, as Chapter 2 does with `divide`. All that call it have to
show then what it requires.

In a build without proofs, plain Rattle has neither the proof nor the check. The sum above is then 0,
without a word.

## A crate

| Path | Contents | Do you review it? |
|---|---|---|
| `src/` | code and contracts | the contracts |
| `specs/` | AnTT definitions that contracts use | yes |
| `proofs/` | proofs; `Invariants.antt` has loop invariants and measures | no |
| `lemmas/` | proofs that other crates import | the statements |
| `BUILD.bazel` | the build rule, with any axioms and unproved modules | yes |

| Command | What it does |
|---|---|
| `bazel build //pkg:name` | proves and compiles; a failure means that something is unproved |
| `bazel run //pkg:name` | the same, and runs it |
| `bazel run //pkg:name.dev` | checks quickly what changed; gives no verdict |
| `rattle build --unproved` | compiles without proofs; no guarantees at all |

The smallest contract, and its proof by the default tactic:

```rattle
{{#include ../../code/rattle/ch02_seven/src/main.rt:main}}
```

```antt
{{#include ../../code/rattle/ch02_seven/proofs/Lib.antt}}
```

## Contracts

| Clause or attribute | Meaning |
|---|---|
| none | no undefined behavior, no IO except through arguments or a static; may panic or never return |
| `requires { P }` | the caller proves `P`; nothing checks it at run time |
| `ensures { Q }` | if the function returns, `Q` holds |
| `#[never_panics]` | does not panic |
| `#[total]` | does not panic, and ends; so it does no IO |
| `#[unconfined]` | may exit and do any IO |
| `#[partial]` | opts out of a crate-wide `#![total]` |
| `prove! { P };` | states a fact in the middle of a body and proves it once |
| `ghost name: { P }` | a field that exists only in proofs: an invariant |

What a contract sees of a value is its **model**:

| Rust type | Model | How to write it |
|---|---|---|
| `u8` to `u128`, `usize` | a natural number | `x` |
| `i8` to `i128`, `isize` | an integer | `x`, with `<ℤ`, `+ℤ`, `pos 5` |
| `bool` | `Bool` | `x ≡ true` |
| `Vec<T>`, `&[T]` | a list | `length v`, `v ++ w` |
| `&T` | what it points to | `x.now` |
| `&mut T` | before the call, and when the borrow ends | `x.old`, `x.new` |
| `Cell<T>`, `RefCell<T>`, `Mutex<T>`, atomics | nothing about the contents | |
| a struct or an enum of yours | its fields, or what its `impl Model` says | `p.price`, or `p` |

`≡` compares models. So two cells are always equal in a contract, whatever they hold (Chapter 7).

A model of your own gives the type of the value, and then one function for a struct, or one for each
variant of an enum:

```rattle
{{#include ../../code/rattle/ch07_till/src/till.rt:type}}
```

A trait can leave the definition to each `impl`, with a ghost member that its contracts use:

```rattle
{{#include ../../code/rattle/ch07_two_tills/src/main.rt:trait}}
```

Ghosts can stand in five places (Chapter 9):

| Where | How to write it | Who gives it |
|---|---|---|
| a field, the type's invariant | `ghost adds_up: { total ≡ sum lines },` | whoever builds or changes the value |
| a snapshot in a field | `issued: Seen<u32>`, in clauses `issued.1` | `Seen::of(&x)` |
| a parameter | `ghost each: { ℕ }` before the clauses | the caller, in `proofs/Invariants.antt`: `f-ghosts = λ _. record { each = … }` |
| a member of a trait | `ghost cents: { Self → ℕ };` | the `impl`: `ghost cents = { … };`, or `specs/Impls.antt` |
| a law of a trait | `ghost modest: { (x : Self) → … };` | `proofs/Impls.antt`, as `impl-TRAIT-for-TYPE-modest` |

A closure's clauses stand after its result type, and its body is then a block. What a function requires
and ensures of a closure `F` is `F-FnOnce.pre f x` and `F-FnOnce.post f x result`.

In `ensures`, the return value is `result`. The prefix `specs.` leads to the crate's
definitions, `types.` to what the compiler generates for your types and constants.

## Operators are obligations

| You write | You prove |
|---|---|
| `a + b`, `a - b`, `a * b`, `-a` | the result fits the type |
| `a / b`, `a % b` | `b` is not zero, and the quotient fits |
| `a << n`, `a >> n` | `n` is less than the number of bits |
| `a[i]`, `&a[i..j]` | the index or the range is within bounds |
| `n as u8` | the number fits |
| arithmetic on floats | the result is not NaN |

When you *want* wrapping, say so: `wrapping_add` and its relatives have no obligation.

Each obligation is a goal with a name of its own. These are Rattle's goals for six functions of one
operator each (Chapter 8):

```text
{{#include ../../code/rattle/output/ch08_operators_goals.txt}}
```

## Ownership

| | Rust | Rattle |
|---|---|---|
| a value goes out of scope | it is dropped | an error, unless its type is `Drop` or `Copy` |
| a type parameter `T` | may be dropped | linear, unless you write `T: Drop` |
| the usual behavior for a type | by default | `#[derive(Drop)]` |
| the end of a value without `Drop` | | a pattern that names every field: `let Sale { cents } = sale;` |
| an early `return`, `?`, `break` | drops what is still there | an error if something linear is still there |
| `*place = new` | drops the old value | an error for a linear one: `mem::replace` gives it back |
| a `Vec` of linear values | | `destroy_empty()`, which requires that it is empty |
| `for` over linear values | | `while let Some(x) = v.pop()`, since a `for` drops its iterator |
| a panic | unwinds, and runs destructors | ends the process, runs nothing |
| `mem::forget` | safe | `unsafe`, as `mem::forget_linear` |
| generics | always specialized | may be compiled once, with sizes passed at run time |
| `str`, `[T]`, `dyn Trait` | types without a size | not types; `&[T]`, `Box<dyn T>` are library structs |
| `T: Trait` in two ways | newtype | a named impl, `impl Ord for P as ByX` |

Safe code can still leave a linear value in a `Slot`, a static or a cycle of `Rc`s. Chapter 10 has the
rules with examples.

## Loops and recursion

What the compiler wants to know about a loop stands in `proofs/Invariants.antt`, in one record for each
function:

```antt
{{#include ../../code/rattle/ch11_coins/proofs/Invariants.antt:invariant}}
```

| You write | It is |
|---|---|
| `loop-x` | the invariant; `x` is the first variable in the loop's test, or the variable of a `for` |
| `loop-x-measure` | a natural number that every turn makes smaller; needed with `#[total]`, and never for a `for` |
| `now.x` | the variable `x` when the program arrives at the loop |
| `now.xs.now` | what the reference `xs` points to at that moment; in a measure just `now.xs` |
| `now.args.x` | the parameter `x` as it was at the call |
| `now.x-iterator` | in a `for x in …`, the elements that are still to come |
| `f-size a b = …` | the measure of a function `f` that calls itself; its contract is the invariant |

If the file is missing, the compiler prints the record that it expects. Chapter 11 shows how to find
the sentence.

## Threads and locks

| Type or function | What it is for |
|---|---|
| `Mutex<T>` | a lock around a value; the ghost invariant of `T` holds whenever nobody has the lock |
| `let x = &mut *guard;` | one borrow for a whole change, so that the invariant is asked for once, at its end |
| `thread::join(f, g)` | two closures on two threads; it returns when both have ended, and their clauses are its result |
| `Half::pair()` | a ghost number in two parts, the slip and its counterpart, which only change together |
| `HasKey`, with `ghost Key` and `ghost key` | the part of a value under a lock that never changes |
| `KeyedMutex<T>`, `lock.with(closure)` | a lock whose key is known to all; in clauses `lock.now.first` |
| `Mutex<T, Leveled>`, `Mutex::with_level` | a lock with a level, given as a ghost in `proofs/Invariants.antt` |
| `total_if { n < this-call.lock_limit }` | ends, if a lock below level `n` may still be taken |
| `guard.unlock()` | gives a lock with a level back; forgetting the guard is refused |

`main` with `#[total]` is proved to be free of deadlock, if every thread gets its turn. Chapter 13 has a
program for each line.

## Effects and system calls

| Clause or attribute | Meaning |
|---|---|
| none | confined: no input or output of its own |
| `#[unconfined]` | anything; `println!` and every caller of it need this |
| `spec { λ run. limited_to (λ _ _. no_effects) this-clauses run }` | only computes; one `λ` after `run` for each parameter |
| `… (λ _. all_but system_calls) …` | anything except system calls of its own |
| `requires io { P }` | the calls so far, `io.old`, fulfill `P` |
| `ensures io { P }` | the calls at the end fulfill `P` |
| `always io { P }` | the calls so far, `io.log`, fulfill `P` after each call; also for a function that never returns |
| `specs/Allows.antt` | limits for a whole module |

The names come from `Rattle.std.specs.System.Io`. In `specs/`, a statement about system calls is a
function from `List Exchange` to types:

```antt
{{#include ../../code/rattle/ch13_print/specs/Lib.antt:5:7}}
```

## Input, output and text

A program at its edge looks nearly as in Rust. These are the parts that Chapter 21 needs to read a day
from its input:

| You write | Note |
|---|---|
| `println!("{what:<9}{:>8}.{:02}", …)` | the usual formats; the function has to be `#[unconfined]` |
| `for line in io::stdin().lines()` | each `line` is a `Result`, and `let Ok(line) = line else { … }` takes it apart |
| `line.split_once(' ')?`, `cents.parse().ok()?` | need no mark, since they do no input or output |
| `fn main() -> u8` | the result is the exit status of the program |

## Unsafe code

| | Rust | Rattle |
|---|---|---|
| an `unsafe` block | trusted, with a `SAFETY:` comment | proved by hand, in separation logic |
| what a function needs of memory | text under `# Safety` | `requires* { .. }`, an assertion about what the caller hands over |
| what a type with a raw pointer owns | known to its author | `unsafe impl Owns`, with the value that contracts see and the assertion behind it |
| one block instead of a function | | a label, `'read: { .. }`, and its contract in `proofs/Invariants.antt` |
| where the proof is | | `f-by_hand` in `proofs/` |

Chapter 12 explains the logic and reads one of these proofs.

## Parts that no chapter uses

They are here so that you recognize them. The crate `appb_corners` has them all, with its verdict.

**A fact in the middle.** `prove!` adds a goal, and what it states is known from there on. Nothing of it is
left in the program:

```rattle
{{#include ../../code/rattle/appb_corners/src/main.rt:prove}}
```

**Signed numbers.** Their model is an integer, `ℤ`, whose operators carry the letter with them. In a clause a
literal needs `pos`, and the body is written as usual:

```rattle
{{#include ../../code/rattle/appb_corners/src/main.rt:signed}}
```

**A second `impl` with a name.** Rust allows one `impl` of a trait for a type. Rattle allows more if they have
names, and the caller chooses, as in `higher::<ByGuests>(a, b)`:

```rattle
{{#include ../../code/rattle/appb_corners/src/main.rt:named}}
```

The named `impl` owes the trait's laws like any other. Our first attempt was `impl Ord for Table as ByGuests`
beside a derived `Eq`, and the compiler asked for all the laws of `Ord`. One of them cannot be proved: two
tables with the same number of guests would have to be equal.

**Floats.** In plain Rattle an operation on floats must not result in NaN. Since an argument may be NaN already,
even a division of two of them is refused:

```text
{{#include ../../code/rattle/output/appb_float.txt:9:9}}
```

If NaN is acceptable, the type `MaybeNan` says so to everyone who gets the result:

```rattle
{{#include ../../code/rattle/appb_corners/src/main.rt:float}}
```

In the Rust dialect the same division of two `f64` is accepted, and `share(0.0, 0.0)` prints `NaN`.

**A default for the crate, and its exception.** With `#![total]` at the top of the crate every function has to
be total. `#[partial]` takes one out:

```rattle
{{#include ../../code/rattle/appb_corners/src/main.rt:partial}}
```

Without the mark the goal `panic!abort-allowed` stays open.

## Common goals and what they ask

| Goal's name | It asks |
|---|---|
| `returns` | the `ensures` at the function's end |
| `f-requires`, `f-x-requires` | the `requires` of a call to `f`; `x` is what gets the result |
| `overflow…`, `cast-x` | an arithmetic result, or a number after `as`, fits |
| `nonzero_div…`, `nonzero_rem…` | the divisor is not zero |
| `not_nan_div…`, … | the result of an operation on floats is not NaN |
| `in_bounds…` | an index is inside the slice |
| `loop-i-init`, `loop-i-preserved` | the invariant of the loop over `i` holds at first, and after each round |
| `loop-i-smaller` | the loop's measure gets smaller, so the loop ends |
| `prove` | the fact in a `prove!` |

Appendix E shows how to read them, and Chapter 16 has all goals of one small function.

## Not in Rattle

`static mut`, `union`, `asm!`, `core::arch`, `include_bytes!`, procedural macros, build
scripts and a package manager are missing. So is unwinding, and any target other than
x86-64 Linux. Most of the standard library is proven safe but has no contract about what it
computes, so there are calls about which you can prove nothing.
