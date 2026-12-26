# Unsafe Code and Separation Logic

> [!NOTE]
> **Sketch, 26 December 2026.** Part III, the hardest chapter of the book. Builds on
> Chapters 7, 8 and 11. Teaches: points-to, the separating conjunction, the frame rule,
> what Iris is, a proof by hand about raw pointers. Takes up again: TPO, Chapter 32.
> Volatility: high for scripts, low for the logic. Checked against: Rattle `3237c14`
> (`docs/BY_HAND.md`). Plan: Section 5.

Until now memory has hardly been mentioned, and that was the borrow checker's doing. While
you hold a `&mut`, nobody else can look, so a proof may pretend that the vector is a list and
that changing it makes a new list. Raw pointers take this away. Two of them may point to the
same byte. Writing through one changes what the other reads, and no type says so.

You could go back to first principles and describe memory as one large map from addresses to
bytes. Every statement would then need a clause for all that did *not* change: writing here
leaves every other address alone, and those too, and those. Proofs about pointers were done
in this way for thirty years, and almost none were done. Separation logic changed that, around
2001, with one new connective. It says "and", and it means "and elsewhere".

**In this chapter you will learn:**

- why ordinary "and" is the wrong connective for facts about memory
- how to read `p ↦ v`, `∗` and `⊢`
- the frame rule, which is the reason that proofs about a function stay small
- how ownership, borrowing and sharing look in this logic, and why Rust fits it so well
- what Iris is, and what Rattle took from it
- how to read a proof by hand about a raw pointer, step by step, without writing one

## Two pointers and one byte

Plan:

- Four lines of unsafe Rust: write through `p`, write through `q`, read `p`. The contract that
  you want to write, and the missing assumption `p ≠ q`. With ten pointers there are 45 such
  assumptions.
- `p ↦ 1 ∗ q ↦ 2` says all of it: two places, and they are different because one owner cannot
  own a place twice.

## A logic of owning

Draft: Read `p ↦ v` as "I own the place at `p`, and it holds `v`". Read `P ∗ Q` as "I own what
`P` describes, and separately what `Q` describes". From this reading the rules follow. You
may not conclude `P ∗ P` from `P`, because owning a place does not make you own two. And you
should be careful with throwing `P` away. These are the two structural rules of Chapter 10.
Separation logic is the substructural logic of TPO's Part V with memory as its subject, and
that is why Rust's ownership and this logic fit together as if one had been designed for the
other.

Plan:

- The frame rule, with a figure: a function's proof mentions its own places only, and
  everything else is carried past untouched.
- Rattle's assertions in a table (from `BY_HAND.md`): `room`, `points`, `own`, `shared`,
  `alive`, and the Rust notion next to each: uninitialized memory, `Box`, a value with all it
  owns, `&T`, a lifetime.
- Fractions: a share of a place lets you read, the whole lets you write. This is `&` and
  `&mut`, as arithmetic.

## In Lean, small

Plan:

- A toy separation logic in one file: heaps as finite maps, `∗` defined by splitting a heap,
  the frame rule proved for a language with load and store. About 150 lines, core Lean only.
- It is a model to think with; say what Iris adds: invariants shared by threads, ghost state,
  step-indexing.

## A proof by hand, read closely

Plan:

- The program from `BY_HAND.md`: write 7 through one pointer, read it through another. The
  script line by line beside the MIR it steps through. The reader is not asked to write one.
- `have`, `storing`, `loading`, `releasing`: each is an entailment used at the front of the
  goal.
- The size of it: some twenty lines for five lines of code. The price of `unsafe` here, and
  what it buys: the block is not trusted, it is proved.

## What is behind a safe interface

Plan:

- `Vec` from Rattle's test crate: raw pointer, capacity, length, and `unsafe impl Owns` that
  says which memory a list owns. From outside: lists, as in Chapter 7. This is the semantic
  typing of TPO, Chapter 32 (RustBelt) as an everyday tool.
- What Rust programmers can use tomorrow: `// SAFETY:` comments written as assertions of
  ownership; Miri, which checks one run.

## Examples

| File | Harness mode | Shows |
|---|---|---|
| `code/lean/Book/Ch12/Separation.lean` | lean | the toy logic and its frame rule |
| `code/rattle/ch12_byte` | rattle, run | the program and proof that the text reads |
| `code/rust/examples/ch12_alias.rs` | rust | aliasing, run under Miri in the image |

> [!IMPORTANT]
> **Open questions.**
>
> - Whether to adapt a second proof (`by_hand/scan`, a loop over raw memory) or leave the
>   reader with one. One is probably right for a first edition.
> - Verify the history before citing: O'Hearn, Reynolds and Yang (CSL 2001), Reynolds
>   (LICS 2002).
> - Is Miri available for Rust 1.100.1 stable in the image? It needs a nightly toolchain.
