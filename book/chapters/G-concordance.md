<!-- verified: rattle 3237c14 -->
# Appendix G · Concordance with Types, Proofs and Ownership

*Types, Proofs and Ownership* (TPO) develops the theory that this book uses. You do not have
to have read it: what we need is explained again here, more briefly. This appendix tells you
where the long version is.

## By chapter of this book

| Here | In TPO | What TPO adds |
|---|---|---|
| 1 The Checker Problem | 31 Proving Programs Correct | a sorting function and a binary search, specified and proved in Lean |
| 2 Rattle in One Sitting | 1 Two Languages, One Idea; 31; 32 | the first steps with Lean; specifications as theorems; what "safe" means, and how it was proved for Rust |
| 3 Propositions as Types, Again | 4, 5, 10 | natural deduction, intuitionism, and the correspondence in full |
| 4 AnTT for Lean Readers | 2 Lean 4 for Rust Programmers | the language that this chapter compares with |
| 5 Types That Mention Values | 30 Dependent Types | Π and Σ, `Vect`, `Fin`, universes, const generics |
| 6 Equality and Computation | 30; 7 for reduction | β-reduction, confluence |
| 7 Values and Their Models | 31; 26 for references | a Lean model that a Rust program is tested against; regions and permissions |
| 8 Contracts and Operators | 31 | `requires` and `ensures` as hypotheses and conclusions |
| 9 Invariants, Ghosts and Laws | 14, 25, 30 | dictionaries, typestate, refinement types |
| 10 Linear by Default | 6, 21 to 25 | structural rules, linear logic, the affine calculus and its safety proof |
| 11 Loops and Termination | 31 | well-founded recursion |
| 12 Unsafe Code and Separation Logic | 32; 26 to 29 | a first separation logic with its laws, `split_at_mut`, RustBelt, Miri; a calculus of borrows |
| 13 Concurrency, Effects and IO | 20 Monads and Effects | effects as types |
| 14 Two Kernels, Two Theories | 5, 10, 12, 30 | classical axioms, proof irrelevance, impredicativity, universes |
| 15 Automation | Appendix D | the tactics of Mathlib |
| 16 One Theorem, Three Ways | 31 | proofs about a model, and tests that compare the program with it |
| 17 Verifying Rust in Place | 31, "The landscape"; 26 | an overview of the tools; why a `&mut` is alone |
| 18 From MIR to Bytes | 9 Type Safety, Proved | a proof by induction over programs, for a whole small language |
| 19 What the Proof Does Not Say | 31, "What a proof gives you"; 2 | theorem and code as two things; subtraction that stops at zero |
| 20 Agents That Prove | 31, "What a proof gives you" | what a proof says, whoever has written it |
| 21 Capstone: a Till with a Proof | 20, 25, 31 | `?` as `bind`, types with states, proofs about a model |
| 22 What Should Survive | 33 The Verdict | the other question: which theory describes the Rust that exists; where to read on |

## By idea

| Idea | TPO | Here |
|---|---|---|
| the structural rules: use twice, throw away | 6 | 10 |
| `Copy` and the exponential `!` | 23 | 10 |
| `Drop` as weakening with an effect | 24 | 10 |
| typestate | 25 | 10, 21 |
| a borrow as a capability with a region | 26 | 12 |
| `&mut` as a pair of old and new value | 31 | 7 |
| a trait as a dictionary | 14 | 4, 9 |
| induction as recursion | 10 | 3 |
| proof irrelevance | 10 | 14 |
| semantic types and `unsafe` | 32 | 12 |
| an effect as a part of the type | 20 | 13 |
| `?` as `bind`, and a loop that may stop | 20 | 21 |
| the gap between a theorem and the code | 31 | 16, 18, 19 |
| `sorry`, axioms and `native_decide` | 1, 2, 31 | 14, 20 |
| types that exclude states | 25 | 10, 21, 22 |

## Terms that differ

| TPO says | This book says | Why |
|---|---|---|
| specification | contract, or statement | a contract is attached to a function |
| affine | affine, and linear | Rattle has both, and the difference matters |
| proposition (`Prop`) | proposition, mere proposition | AnTT has no `Prop` |
| ghost code | ghost field, ghost member | Rattle's terms |
