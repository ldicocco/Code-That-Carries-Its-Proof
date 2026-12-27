<!-- verified: rattle 3237c14 -->
# Appendix C · An AnTT, Lean and Rust Dictionary

Read a row from the column that you know. An empty cell means that there is nothing
corresponding, which is information too. The AnTT forms are those of the book's checked
files and of AnTT's primer at the pin.

## Files and names

| | AnTT | Lean 4 | Rust |
|---|---|---|---|
| project file | `antt-project.json` | `lakefile.toml` | `Cargo.toml` |
| root module | `src/Lib.antt` | `Book.lean` | `src/lib.rs` |
| child module | `pub mod Ch03` | `import Book.Ch03` | `pub mod ch03;` |
| bring names in | `from M use a, b` | `open M (a b)` | `use m::{a, b};` |
| rename | `use M as N` | `open M renaming a → b` | `use m as n;` |
| visible outside | `pub` | default, `private` hides | `pub` |
| comment | `-- …`, `{- … -}` | `-- …`, `/- … -/` | `// …`, `/* … */` |
| check it | `antt check src` | `lake build` | `cargo check` |
| compute a term | `antt nf FILE NAME` | `#reduce`, `#eval` | |

## Definitions

| | AnTT | Lean 4 | Rust |
|---|---|---|---|
| definition | `f : A → B` then `f x = e` | `def f (x : A) : B := e` | `fn f(x: A) -> B { e }` |
| theorem | the same | `theorem f … : P := …` | |
| always unfolded | `abbrev` | `abbrev` | |
| opened on request | `unfolding f` | `unfold f` | |
| function value | `λ x. e` | `fun x => e` | `\|x\| e` |
| implicit argument | `{x : A}` | `{x : A}` | inferred type parameter |
| giving it | `f {x = e}` | `f (x := e)` | `f::<T>` |
| instance argument | `⦃p : C A⦄` | `[C A]` | `A: C` |
| an instance | `instance i : C ℕ` | `instance : C Nat` | `impl C for u64` |
| local name | `let x = e in b` | `let x := e; b` | `let x = e; b` |
| a gap | `?`, `?name` | `sorry`, `?_` | `todo!()` |
| let the checker find it | `_` | `_` | `_` |
| an assumption without proof | `axiom f : A` | `axiom f : A` | |

## Data

| | AnTT | Lean 4 | Rust |
|---|---|---|---|
| sum type | `data T : Type 0 where` | `inductive T where` | `enum T` |
| product type | `record P : Type 0 where` | `structure P where` | `struct P` |
| a value of it | `record { a = 1; b = 2 }` | `{ a := 1, b := 2 }` | `P { a: 1, b: 2 }` |
| changed copy | `record p { a = 3 }` | `{ p with a := 3 }` | `P { a: 3, ..p }` |
| match | clauses, or `elim e [ p ↦ a \| q ↦ b ]` | `match e with \| p => a` | `match e { p => a }` |
| pair | `(a, b)`, `.0`, `.1` | `(a, b)`, `.1`, `.2` | `(a, b)`, `.0`, `.1` |
| choice | `A ⊎ B`: `inl`, `inr` | `A ⊕ B`: `.inl`, `.inr` | `Result<A, B>` |
| indexed data type | `data V (A : Type 0) : ℕ → Type 0 where` | `inductive V (α : Type) : Nat → Type where` | const generics, in part |
| index below `n` | `(i : ℕ) × (i < n)` | `Fin n` | |
| option | `some x`, `none` | `some x`, `none` | `Some(x)`, `None` |
| list | `x ∷ xs`, `[]`, `[ a, b ]` | `x :: xs`, `[]`, `[a, b]` | `vec![a, b]` |

## Logic

| | AnTT | Lean 4 |
|---|---|---|
| implication, for all | `A → B`, `(x : A) → P x` | `A → B`, `∀ x, P x` |
| and | `A × B`, flat | `A ∧ B` |
| or, with the side | `A ⊎ B` | `A ⊕ B` |
| or, without it | `A ∨₁ B` | `A ∨ B` |
| there is, with the witness | `(x : A) × P x` | `{ x // P x }` |
| there is, without it | `∥ ((x : A) × P x) ∥₁` | `∃ x, P x` |
| if and only if | `A ↔ B`: `.0`, `.1` | `A ↔ B`: `.mp`, `.mpr` |
| falsity, negation | `⊥`, `¬ A` | `False`, `¬A` |
| truth | `Unit`, `tt` | `True`, `trivial` |
| from falsity, anything | `absurd h` | `h.elim`, `absurd` |
| decided | `Dec A`: `yes`, `no` | `Decidable A`: `isTrue`, `isFalse` |
| a type of statements | `IsProp A` | `Prop` |
| two proofs are equal | from `IsProp A`; `hlevel` finds it | `rfl` |
| excluded middle | `Prim.Axiom.lem`, opt-in | `Classical.em` |

## Equality

| | AnTT | Lean 4 |
|---|---|---|
| the statement | `a ≡ b` | `a = b` |
| the two are the same | `refl` | `rfl` |
| backward | `sym p` | `p.symm` |
| one after the other | `p ∙ q` | `p.trans q` |
| apply a function | `ap f p` | `congrArg f p` |
| carry along an equation | `subst P p x` | `p ▸ x` |
| functions that agree | `fun_ext h` | `funext h` |
| a chain | `a ≡⟨ p ⟩ b ≡⟨ q ⟩ c ∎` | `calc a = b := p; _ = c := q` |
| different | `a ≢ b` | `a ≠ b` |
| a quotient | a constructor for a path; `Quot` of `std.Quot` | `Quot`, `Quot.mk`, `Quot.lift` |
| related things are equal in it | the path constructor | the axiom `Quot.sound` |
| equality of values with a proof inside | `Σ_prop_path prop p` | `Subtype.ext p` |
| two types with an invertible map | equal, by `ua` | not equal in general |

## Results, and stopping early

The AnTT forms are those of `RattleGenerated.Prelude`, which Rattle's `specs/` use. They stand for the values
of Rust's types, so the constructors have Rust's names.

| | AnTT, in Rattle's prelude | Lean 4 | Rust |
|---|---|---|---|
| a value or none | `Option A`: `Some x`, `None` | `Option α`: `some x`, `none` | `Some(x)`, `None` |
| a result or an error | `Result A E`: `Ok x`, `Err e` | `Except ε α`: `.ok x`, `.error e` | `Ok(x)`, `Err(e)` |
| stop at the first failure | `elim (f x) [ None ↦ Err e \| Some y ↦ … ]` | `match`, or `let y ← f x` in a `do` | `let y = f(x)?;` |
| the same along a list | a recursive function | `xs.foldlM step start` | `for` with `?` |
| a choice by a test | `cond (leb a b) x y` | `if a ≤ b then x else y` | `if a <= b { x } else { y }` |

## Asking about a definition or a proof

| You want to know | AnTT | Lean 4 |
|---|---|---|
| its type | `antt type FILE f` | `#check f` |
| its text | `antt print FILE f` | `#print f` |
| what it computes to | `antt nf FILE f` | `#reduce f`, `#eval f` |
| whether a computation has this result | `check : f 2 ≡ 3`, proved by `refl` | `#guard f 2 = 3` |
| what is still open | `antt check FILE` prints each hole with its goal | the editor; a warning for each `sorry` |
| what it rests on | `antt report FILE`: "axioms" and "trust" | `#print axioms f` |
| the same verdict without a cache | `antt check --no-cache` | `lake env leanchecker MODULE` |
| the opinion of another kernel | `antt-core CACHE_FOLDER` | an external checker (Appendix F) |

A lemma that a tactic should always use is marked where it stands in Lean, with `@[simp]` or `@[grind]`.
AnTT collects lemmas under a name, `ruleset default_tactic = (auto, law)`, and whoever wants them imports it.

## Contracts, in four notations

How the verifiers of Chapter 17 and Rattle write the same things about a parameter `x: &mut T`.

| | Rattle | Verus | Creusot | Aeneas, in Lean |
|---|---|---|---|---|
| what the caller owes | `requires { … }` | `requires` | `#[requires(…)]` | a hypothesis of the theorem |
| what they get | `ensures { … }` | `ensures` | `#[ensures(…)]` | `f x ⦃ r => … ⦄` |
| the value before | `x.old` | `old(x)` | `*x` | the argument |
| the value when the borrow ends | `x.new` | `final(x)` | `^x` | the result |
| the mathematical model | `x` itself, by its type's `Model` | `x@`, by `View` | `x@`, by `View` | `x.val` |
| equality of | models | values, or models with `@` | values, or models with `@` | values |
| a loop | in `proofs/Invariants.antt` | `invariant`, `decreases` | `#[invariant]`, `#[variant]` | `loop.spec_decr_nat` |
| a type's invariant | a `ghost` field | a function marked as the type's invariant | `impl Invariant` | a hypothesis, or a structure |
| a lemma | a term in AnTT | `proof fn` | `#[logic] fn` | `theorem` |
| an old state, for the proof | a ghost | `let ghost` | `snapshot!` | not needed |

## Orders and their laws

| | AnTT, in Rattle's `core` | Lean 4 | Rust |
|---|---|---|---|
| the result of a comparison | `Less`, `Equal`, `Greater` | `.lt`, `.eq`, `.gt` | `Less`, `Equal`, `Greater` |
| the comparison | `cmp` in `Ord-Members` | `compare`, in `Ord` | `cmp`, in `Ord` |
| its laws | `cmp.IsTotalOrder` | `Std.TransOrd`, `Std.LawfulEqOrd` | text in the documentation of `Ord` |
| laws for a key | `laws.total_on` | `compareOn` and its instances | |
| one key and then another | `cmp.and_then`, `laws.then_total` | `compareLex` | `Ordering::then` |

## Loops

| Read | Rattle | Lean 4 |
|---|---|---|
| a loop | `while`, `for` | a function whose arguments are the variables that change |
| its invariant | `loop-x = λ now. …` | a theorem about every value of these arguments |
| its measure | `loop-x-measure = λ now. …` | `termination_by …` |
| the measure gets smaller | the goal `loop-x-smaller` | `decreasing_by …` |
| the measure of a function `f` | `f-size` | `termination_by …` |
| induction along the calls of `f` | the contract of `f` at the inner call | `fun_induction f a b` |
| a loop in a `do` block | | `mvcgen`, and `⇓⟨place, x⟩ => ⌜…⌝` for its invariant |

## Separation logic

| Read | Chapter 12, in Lean | Rattle |
|---|---|---|
| I own a share of the place, and it holds `v` | `points q p v` | `points c q p v` |
| I own the place, whatever it holds | | `room c p` |
| and, separately | `P ∗ Q` | `P ∗ Q`; in a formula `⋆` |
| can be traded for | `P ⊢ₛ Q` | `P ⊢ Q`, which may forget a part |
| a fact, which owns nothing | `fact φ` | `observed λ _. φ` for facts about last values; a plain clause |
| one trade after the other, one on each side | | `a ⨾ b`, `mono a b` |
| step over a load, a store | `loading`, `storing` | `loading`, `storing` |
| change what is held | `trading` | `have [ ins ] [ outs ]`, `update` |

## Threads and effects

| Read | Rattle | Lean 4 |
|---|---|---|
| does no input or output | no mark | a type without `IO` |
| may do some | `#[unconfined]`, or a clause with `io` | `IO α` |
| what it has done so far | `io.log`, a list of system calls | nothing in the type `IO α` says it |
| at every moment | `always io { … }` | a theorem about every run of a model |
| a lock | `Mutex<T>` | `Std.Mutex α` |
| what a lock guards | the ghost invariant of `T` | an invariant of the model |
| all schedules | the clauses of `thread::join` | an induction over the list of steps |

## Numbers

| | AnTT, native | AnTT, unary | Lean 4 |
|---|---|---|---|
| module | `Prim.Native.Nat` | `std.Nat` | core |
| type | `ℕ` | `ℕ` | `Nat` |
| constructors | `zero`, `suc n` | `zero`, `suc n` | `0`, `n + 1` |
| a numeral in a pattern | no: write `zero` | no | yes |
| `n + 0` and `n` | equal by `omega` | the same by `refl` | the same by `rfl` |
| `0 + n` and `n` | equal by `omega` | equal by a lemma | equal by a lemma |
| `a - b` for `a < b` | 0 | 0 | 0 |
| laws | `native.Nat` | `std.Nat` | `Nat` |

The last row but one deserves a second look whenever you read a contract.
