<!-- verified: rattle 3237c14 -->
# Reading Goals and Refusals

A proof checker's messages are longer than a compiler's, and most of their length is
context. This appendix shows how they are built, so that you find the one line that
matters. All messages that are printed here are captured, AnTT's from the files in `code/antt/messages` and
Rattle's from the crates in `code/rattle`.

## The parts of a goal

```text
{{#include ../../code/antt/messages/ch04_goals.txt}}
```

| Part | What it is |
|---|---|
| `ch04_goals.antt:12:26` | file, line, column of the hole |
| `x : ℕ` … | the context: what you have |
| `unfolding sum` | definitions that are open here |
| after `⊢` | the goal as it was written |
| `(computed: …)` | the goal after computing; read this first |
| "computes no further" | which argument has to be known before a call can go on |

If the last part names a variable, a case distinction on that variable is the usual next
step. If it names a closed definition, open it or use a lemma about it.

## A refused proof

**The two types differ.** Look at the end of the first message, where the expected type and
the one that was found stand next to each other, and then at any note about unfolding:

```text
{{#include ../../code/antt/messages/ch04_shut.txt}}
```

**A tactic found nothing.** When it prints values, the goal is false for them. Compare them
with what you know. If your context excludes them, the tactic lacks a fact. If it does not,
your claim is wrong:

```text
{{#include ../../code/antt/messages/ch04_tactic.txt}}
```

The message for the bill splitter that loses cents is of this kind. `grind` prints a total
of 1 and 2 guests, the counterexample that Chapter 1 found by searching:

```text
{{#include ../../code/antt/messages/ch16_naive.txt}}
```

**A case is missing.** AnTT writes the clause that you have to add:

```text
{{#include ../../code/antt/messages/ch03_a_from_or.txt}}
```

**The recursion does not get smaller.**

```text
{{#include ../../code/antt/messages/ch03_never_ends.txt}}
```

**A name is not in scope.** Think of the missing spaces first:

```text
{{#include ../../code/antt/messages/ch04_spaces.txt}}
```

## Is the goal false?

A tactic that prints values has found a way in which everything that it *read* holds and the
goal fails. Check the values against what you know (Chapter 15):

| The values are | It means | Do this |
|---|---|---|
| possible | the goal is false | change the statement, or add a hypothesis |
| absurd | the tactic lacks a fact | list the lemma that excludes them |
| not there: "it stopped" | nothing was decided | a smaller step, then a higher limit |

## Kinds of errors

Most of these occur in the book's files. `ExpectedRecord`, `CannotInfer`, `DependsOnUnadmitted`,
`ResourceLimit`, `Parse` and `Layout` are here because you will meet them as soon as you write proofs
yourself. AnTT's primer explains them.

| Kind | Meaning | First thing to try |
|---|---|---|
| `Scope` | a name is unknown | the `use` line that the message prints; spaces |
| `TypeMismatch` | a term has another type | `unfolding`, or `omega` for arithmetic |
| `RewriteUndetermined` | an equation could be applied forever, or in several places | take it off the list of `simp`; use it once with `rw` |
| `MissingCases` | a clause is missing | paste the one that it prints |
| `NotStructural` | a recursive call is not on a smaller part | recurse on something that shrinks |
| `ConstructorOfWrongType` | a pattern does not belong to this type | is the value truncated (`∥ … ∥₁`)? |
| `ExpectedRecord` | a tuple pattern or `.0` stands where AnTT does not see a pair | `abbrev` or `unfolding` for the type's definition; give an implicit argument |
| `TacticRefused`, `NoProofFound` | a tactic gave up | read the values; list a lemma |
| `BoundaryMismatch` | a clause for a path constructor does not agree with the clauses for its ends | the function must not see the difference; prove that it does not |
| `AxiomNotAccepted` | a proof rests on an axiom that the project does not list | find a proof without it, or list it and say so |
| `CannotInfer` | nothing says what type is expected | parentheses round a tactic's list; a typed `let` |
| `DependsOnUnadmitted` | something it uses was refused | repair that first |
| `ResourceLimit` | the step limit was reached | smaller steps, fewer lemmas |
| `Parse`, `Layout` | the file could not be read; nothing in it was checked | repair this before all else |

The exit status is 0 for "accepted", 1 for "refused", 2 for a wrong call and 3 when a limit
was reached. A script must not treat 3 like 1: nothing was decided.

## Goals from Rattle

Rattle turns each function into goals and prints those that no tactic closed, with what is
known at that place in the program. The names are made from the code:

| Name | What has to be proved |
|---|---|
| `returns` | the `ensures`, at the end of the function |
| `returns-clause-fair` | only the `ensures` that is named `fair` |
| `g-requires`, `g-x-requires` | what `g` requires, at the call; `x` is what gets the result |
| `overflow_add-x`, … | that an operation's result fits; `x` is what gets the result |
| `cast-x` | that a number fits the type after `as` |
| `nonzero_div-x`, `nonzero_rem-x` | that the divisor is not zero |
| `in_bounds-xs` | that an index into `xs` is within bounds |
| `loop-i-init` | that the invariant holds before the loop over `i` |
| `loop-i-preserved` | that one round preserves it |
| `loop-i-smaller` | that one round makes the measure smaller |
| `loop-i-finite` | that the iterator of a `for` ends; the library knows this for a slice |
| `f-smaller` | that the size is smaller when `f` calls itself |
| `overflow_shl-x` | that a shift is less than the width |
| `not_nan_div-x`, … | that an operation on floats does not give NaN (Appendix B) |
| `invariant_of-x` | that the changed value `x` meets the invariant of its type; the line below the goal quotes it |
| `prove` | the fact in a `prove!` |
| `…-allowed` | that a call that may panic, not end or ask the system is allowed here: `panic!abort-allowed` for a `panic!` |

An open goal comes with everything that is known there, one named entry on a line. The goal itself is
the last line that counts. This is what the compiler prints about Chapter 16's function when the limit
on its slice is missing, from the function's name to the goal:

```text
{{#include ../../code/rattle/output/ch16_no_limit.txt:1:17}}
```

Read it from the bottom. The goal asks whether the length fits into 32 bits. Then look for `len` above
it. Its `range` says only that it is below the size of the address space, which is not enough. So
either the contract has to say more, or the code has to test the length. A proof refers to these
entries by their names, as in `known.len.range`.

When the default tactic has tried and failed, its report stands below the goal. If it has found values,
they are there too. This is Chapter 2's sum that need not fit:

```text
{{#include ../../code/rattle/output/ch02_tip.txt:1:12}}
```

| The line says | It means |
|---|---|
| "goals that proofs/ doesn't answer" | there is no proof and no default tactic; nothing has been tried |
| "goals that its tactic doesn't prove" | the default tactic has tried |
| "the hypotheses hold, and the goal fails, … at" | a counterexample, with full names: `known.args.tip` is the argument `tip` |
| "change the statement, or bring in a hypothesis …" | advice for the general case; it does not know which of the two is right |
| "answer each goal in proofs/, like this" | a proof to begin with, for the first open goal |

A counterexample comes from the tactic, and nobody has checked it. If you find it possible, the code,
the contract or an invariant is wrong. If it cannot happen, a fact is missing among those above the
goal. A message without values, such as that for `ch16_no_limit`, decides nothing.

Above the goal, some names come back again and again. They tell where a fact comes from:

| Name | What it is |
|---|---|
| `args`, `requires` | the arguments, and what the contract says about them |
| `ranges` | what is left of the types of numbers: `args.x < 2 ^ 8` |
| `f` | the result of a call to `f`, and what `f` ensures |
| `borrow-f` | what was lent to `f`, with the value `new` that it will have when the borrow ends |
| `end-x` | what became known when `x` was given back |
| `invariant_of-x` | among the facts: the invariant of a value whose fields are used |
| `fields_of-x` | the fields of a value whose type has a model, and the equation `is` between them and the model |

This is Chapter 7's function that overwrites a share instead of adding to it. `end-value` shows what the
program wrote:

```text
{{#include ../../code/rattle/output/ch07_end.txt:12:12}}
{{#include ../../code/rattle/output/ch07_end.txt:14:14}}
{{#include ../../code/rattle/output/ch07_end.txt:16:16}}
```

Some refusals come from the front end, before there are any goals:

| Message | What it means |
|---|---|
| "this kind of clause can't read a parameter's `new`" | a `requires` speaks about the value after the call |
| "this impl owes `Ord`'s `total: …`; export …" | a law of the trait has no proof; the message says under which name the compiler looks for it |
| "a value that can't be dropped is lost here" | a linear value is still there at this `?`, `return` or end of a scope; the note says where it came from (Chapter 10) |
| "write the clause `apply (… .Expense field-0) books = …`" | a type has a new constructor, and a definition or a proof does not know it yet (Chapter 21) |
| "this rests on the axiom `…`" | a proof uses an axiom that the crate's build file does not list (Chapter 20) |
| "the contract of `f` lets it run forever or panic" | a `#[total]` function calls one that is not; the goals are `f-ends` and `f-allowed` |
| "this assignment would lose a value …" | the old value of a linear type is overwritten; use `mem::replace` |
| "`f` is recursive and has to end, so it needs a size" | a `#[total]` function calls itself; write `f-size` in `proofs/Invariants.antt` (Chapter 11) |
| "the function around this uses `…`, which may do any IO" | a confined function calls an unconfined one; pass the result out, or mark both (Chapter 13) |
| "to rule out deadlock, a thread takes locks in order of falling level" | the lock that is taken has no level below those that are held (Chapter 13) |
| "the guard goes to another function, line 30, which can't pay the lock's debt" | a lock with a level has to be given back by `unlock` or at the end of a scope |
| "`.cents` projects from a record, but this has type …" | a clause, or a derived impl, names a field of a type whose model has no such field |

Three causes account for most of the goals that stay open:

1. **A specification that is closed.** A plain `pub f` in `specs/` is opaque to proofs. Mark
   a shorthand `abbrev pub`, or prove a lemma about it.
2. **A loop that says too little.** After a loop, only its invariant is known. The message helps here:

   ```text
   {{#include ../../code/rattle/output/ch11_coins_refused.txt:23:23}}
   ```

   If the tactic finds numbers for which the goal is false, and you know that the program never gets to
   such a state, then the reason why it does not is what the invariant forgot to say.
3. **A callee that says too little.** A call is known only by its contract. If `count()` says
   nothing about its result, nothing follows. Chapter 8 has the smallest example, `ch08_silent`.

If many goals are open, take them in this order: false ones first, then arithmetic, then invariants, then the
clauses. Chapter 21 does this with a list of 38.

## Refusals by the verifiers of Chapter 17

| Tool | Message | Meaning |
|---|---|---|
| Kani | `Failed Checks:` with your text or one of its own | there is an input; `--concrete-playback=print` shows it |
| Kani | `unwinding assertion loop 0` | the bound for loops is too small; nothing else was decided |
| Verus | `postcondition not satisfied`, `invariant not satisfied …` | no proof was found; the code or a hint is wrong |
| Verus | `recommendation not met` | often the reason for the error below it |
| Creusot | `Goal …: ✘` | at least one goal of this function was not proved by any solver |
| Aeneas | an error of Charon or Aeneas | the function uses something that it cannot translate |
| Aeneas, in Lean | `unsolved goals` | as for every Lean proof: read the goal |

Only Kani's first message proves that something is wrong. All the others say that nobody has shown
the opposite.

## Accepted, with a warning

A warning refuses nothing, and it can be more important than an error. If a name in a pattern is also
the name of a definition, the pattern does not compare with it:

```text
{{#include ../../code/antt/messages/ch19_captured.txt}}
```

Lean's linter says of the same definition that the variable "is not explicitly referenced". In a
clause of Rattle there is no warning at all. Chapter 19 has this case and five others in which
everything is accepted and the statement says too little.

## Errors in Lean, for comparison

| AnTT | Lean 4 |
|---|---|
| `TypeMismatch` | `type mismatch` |
| `MissingCases` | `missing cases` |
| `NotStructural` | `fail to show termination` |
| `NoProofFound` | the tactic's own message, with the goal |
| `Scope` | `unknown identifier` |
