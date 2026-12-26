# Invariants, Ghosts and Laws

> [!NOTE]
> **Sketch, 26 December 2026.** Part II, its last chapter. Builds on Chapters 7 and 8.
> Teaches: type invariants as ghost fields, ghost parameters and snapshots, ghost members of
> traits, lawful `Ord` and `PartialEq`, contracts of closures. Volatility: high (the
> documentation calls this syntax unsettled). Checked against: Rattle `3237c14`. Plan:
> Section 5.

"This field is always sorted. Do not change it without calling `rebuild`." Every code base
has such comments. They state a property that the types do not, and that the code around them
needs in order to be right. They are obeyed until someone who has not read them, a new
colleague or a model with a limited context, adds a method.

Rust offers one defense, privacy: keep the field private, and only this module can break the
rule. That narrows the search for the culprit, and it says nothing about what the rule *is*. A
type with an invariant says it, in a form that a machine holds everyone to.

**In this chapter you will learn:**

- how a field that does not exist at run time can carry a proof
- when an invariant must hold, and when it may be broken for a moment
- how a ghost value lets a contract speak of something that the program has forgotten
- what the laws of `Ord` are, and what your standard library does when they are broken
- how a trait can carry a specification, so that generic code can be verified once
- how a closure's contract travels through a higher-order function

## A field for the proof

Plan:

- `Receipt { lines: Vec<Line>, total: u32, ghost adds_up: { … } }`, the running example. It is
  the record with a proof field that Lean's `structure` gives (Chapter 5's subset), attached
  to a type that lives in memory.
- Who proves it: whoever builds or changes a value. Who gets it: whoever holds one.
- Two updates that belong together, `push` and `+=`: between them the invariant is false.
  When exactly Rattle asks for it.

## Refinement: two views of one type

Plan:

- Invariant and model together: the model says *which* value, the invariant says that there
  is one. Draft a small ring buffer: `len`, `head`, an array of slots, seen as a list.
- What the client reads: three contracts about lists. What the client need not read: all the
  rest.

## Ghosts that remember

Plan:

- `Seen<T>`: a snapshot that takes no space, so that a type can say "never more than at the
  start" (`Countdown` in Rattle's reference).
- Ghost parameters, `ghost limit: { ℕ }`: the caller provides a number that the code never
  sees.
- Compare Verus's `Ghost` and `Tracked`; ghost *resources* wait for Chapter 13.

## Laws

Draft: Give Rust's `sort` an `Ord` that is not an order, and the documentation promises only
that nothing undefined happens. The result may be unsorted, and the sort may panic. The laws
of `Ord` are in the documentation, in English, and the compiler cannot see them. Lean's
class of lawful orders contains them as fields, so an instance that breaks one cannot be
written down (TPO's Chapter 14 made the same point about monoids).

Plan:

- Rattle's rule: a handwritten `PartialEq` or `Ord` must prove its laws, in `specs/Impls.antt`
  and `proofs/Impls.antt`. Show an unlawful `Ord` by a float key, in Rust (a program that
  shows the sort misbehave) and in Rattle (a goal that cannot be proved).
- Named impls (`as ByX`) in one paragraph: with laws attached, two orders on one type are two
  things to prove.

## Traits that specify

Plan:

- Ghost members of a trait: each impl says what `value` means, and generic code proves things
  about every impl at once. The example `Score` from the reference, replaced by `Priced`.
- The counterpart in Rust is a comment, in Lean a class with proof fields.
- Closures: `requires` and `ensures` after the parameters, `F-FnOnce.pre` and `.post` in the
  contract of whoever takes the closure, `F: Unconditional`.

## Examples

| File | Harness mode | Shows |
|---|---|---|
| `code/rattle/ch09_receipt` | rattle, run | an invariant kept over two updates |
| `code/rattle/ch09_ring` | rattle, run | invariant and model together |
| `code/rust/examples/ch09_unlawful.rs` | rust | what an unlawful `Ord` does to a sort |
| `code/rattle/refused/ch09_unlawful` | rattle-fail, message | the law that has no proof |
| `code/lean/Book/Ch09/Lawful.lean` | lean | laws as fields of a class |

> [!IMPORTANT]
> **Open questions.**
>
> - When is an invariant checked: at each assignment, at the end of a borrow, at a call? Find
>   the rule in `compiler/proving/statements/README.md` and test it with a crate.
> - `Slot` and arrays: is the ring buffer provable without a proof by hand? The reference
>   has a stack of this kind with two lemmas.
> - Whether the current `sort` panics on the chosen unlawful order, on Rust 1.100.1.
