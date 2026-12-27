# Rattle crates

One folder for each crate. Those in `refused/` must be refused, and the harness checks for which
goal. `output/` has what the compiler printed, written by the harness.

| Crate | Chapter | What it shows |
|---|---|---|
| `ch02_seven` | 2 | the smallest total program: its exit status is 7 |
| `ch02_max` | 2 | a contract, and the default tactic that proves it |
| `ch02_max_by_hand` | 2 | the same with its proof written out |
| `ch02_bill` | 2 | the arithmetic of the bill, and a program that prints |
| `ch02_rust` | 2 | `ch01_weak_suite.rs` from `code/rust`, unchanged, in the Rust dialect |
| `ch02_tip_rust` | 2 | a sum that overflows: in the Rust dialect it panics |
| `ch02_moved` | 2 | Rust code that calls one function with a contract |
| `refused/ch02_max_open` | 2 | no proof and no default tactic |
| `refused/ch02_min` | 2 | the branches are exchanged: a counterexample |
| `refused/ch02_nobody` | 2 | no `requires`: division by zero |
| `refused/ch02_lost` | 2 | the remainder is forgotten |
| `refused/ch02_tip` | 2 | the sum may not fit; the harness also runs it without proofs |
| `refused/ch02_index` | 2 | an index may be out of bounds; without proofs it reads past the slice |
| `refused/ch02_unchecked` | 2 | Rust code that does not check what the contract requires |
| `ch07_average` | 7 | clauses calculate without an upper end, and stop at zero below |
| `ch07_borrows` | 7 | `old`, `new` and `now`; a function that lends one of two places |
| `ch07_last` | 7 | a function that lends a place of a slice, and its caller |
| `ch07_till` | 7 | a type with a model; a method whose effect the model does not show |
| `ch07_two_tills` | 7 | two types with one model behind a trait, and a generic client |
| `ch07_buffers` | 7 | two vectors that differ only in capacity are equal |
| `ch07_cells` | 7 | verified and wrong: a contract sees nothing inside a `Cell` |
| `refused/ch07_average` | 7 | the same formula in the clause and in the code: the sum may not fit |
| `refused/ch07_end` | 7 | `=` instead of `+=` through a lent place; what is known when a borrow ends |
| `refused/ch07_future` | 7 | a `requires` that reads `new` |
| `refused/ch07_fields` | 7 | no model, and a contract that forgets a field |
| `refused/ch07_count` | 7 | a question that the model cannot answer |
| `refused/ch07_compare` | 7 | a derived `==` that would see more than the model |
| `ch08_operators` | 8 | one function for each operator that can go wrong |
| `ch08_halves` | 8 | three lines whose goals are derived by hand in the text |
| `ch08_price` | 8 | an index, with the burden on the caller, in the result or in the body |
| `ch08_calls` | 8 | a caller, and a contract that says enough for it |
| `ch08_forever` | 8 | false promises, kept by functions that never return |
| `ch08_drafts` | 8 | five weak contracts with wrong bodies that they accept, and a sixth |
| `refused/ch08_operators` | 8 | the operators without a `requires` |
| `refused/ch08_silent` | 8 | the caller again, and a contract that says too little |
| `refused/ch08_forever` | 8 | the same functions with `#[total]` |
| `refused/ch08_drafts` | 8 | the wrong bodies against the last contract |
| `ch09_receipt` | 9 | an invariant that connects two fields, kept over two statements |
| `ch09_spike` | 9 | a stack in an array: invariant and model together |
| `ch09_ghosts` | 9 | a snapshot in a field, and a ghost parameter |
| `ch09_order` | 9 | an order by hand, with its laws in `proofs/Impls.antt` |
| `ch09_priced` | 9 | a trait with a specification and a law, and generic code that uses them |
| `ch09_closures` | 9 | the contract of a closure, passed on by a higher-order function |
| `refused/ch09_half` | 9 | two changes that forget the other field |
| `refused/ch09_early` | 9 | a value that is lent while its invariant is broken |
| `refused/ch09_unlawful` | 9 | an order that is none, and a proof of that |
| `refused/ch09_priced` | 9 | the generic code without the law |
| `ch10_voucher` | 10 | a linear type that ends in a pattern, with contracts |
| `ch10_sale` | 10 | something that was begun and has to be finished |
| `ch10_drawer` | 10 | a vector of linear values, and an assignment that gives the old one back |
| `ch10_leak` | 10 | verified, and the voucher is lost: what linearity does not promise |
| `refused/ch10_lost` | 10 | five ways to lose a voucher or to use it twice |
| `refused/ch10_sale` | 10 | a `?` that forgets an open sale |
| `refused/ch10_generic` | 10 | a type parameter without bounds may be neither copied nor dropped |
| `ch11_coins` | 11 | an invariant and a measure |
| `ch11_total` | 11 | the sum of a list, with `while` and with `for` |
| `ch11_recursion` | 11 | a function that calls itself, and the same as a loop |
| `ch11_fuel` | 11 | a loop that ends because it may give up |
| `ch11_search` | 11 | binary search |
| `ch11_hangs` | 11 | proved, and for some prices it never comes back |
| `refused/ch11_coins` | 11 | four wrong invariants and measures, one for each question of a loop |
| `refused/ch11_recursion` | 11 | a function that calls itself, without a size |
| `refused/ch11_collatz` | 11 | a loop for which nobody has a measure |
| `refused/ch11_search` | 11 | three mistakes in a binary search |
| `ch13_drawer` | 13 | a lock around a value that has an invariant |
| `ch13_doors` | 13 | two doors, two threads, one number of guests |
| `ch13_levels` | 13 | two locks, two threads, and nobody waits forever; the exit status is 7 |
| `ch13_quiet` | 13 | functions that say what they do not do |
| `ch13_print` | 13 | a program that says what it prints |
| `ch13_board` | 13 | a program that never ends, and what it promises |
| `refused/ch13_drawer` | 13 | between two borrows, everybody may look |
| `refused/ch13_gap` | 13 | what one knows about a number behind a lock |
| `refused/ch13_two_steps` | 13 | an update that is lost, although every access is under the lock |
| `refused/ch13_levels` | 13 | locks in the wrong order, and one that is never given back |
| `refused/ch13_quiet` | 13 | a function that prints and does not say so |
| `refused/ch13_limit` | 13 | a function that claims to do nothing but compute, and needs memory |
| `ch16_split` | 16 | the bill, split in place; its contract uses `Fair` from `code/antt/src/Ch16.antt` |
| `ch16_bill` | 16 | a program that calls it |
| `refused/ch16_naive` | 16 | the remainder is lost: the goal `fair` stays open |
| `refused/ch16_no_limit` | 16 | no limit on the number of guests: a conversion may lose bits |
| `ch20_claim` | 20 | the statement about the drawer, which only a person changes |
| `ch20_drawer` | 20 | the function and its proof, written by a language model |
| `ch20_try12` | 20 | another function and proof for the same statement, after eleven refusals |
| `refused/ch20_try01`, `ch20_try03`, `ch20_try11` | 20 | the first, third and eleventh of them, as recorded |
| `refused/ch20_half` | 20 | a lazy body that promises less; proved by itself, and refused by the gate, like the next three |
| `refused/ch20_requires` | 20 | the same body with a stronger precondition |
| `refused/ch20_own_name` | 20 | the same body, and `sum` means something else |
| `refused/ch20_forever` | 20 | a body that never returns |
| `refused/ch20_axiom` | 20 | a proof that takes the goal for granted |
| `ch21_till` | 21 | the core of the till: a statement, types that remove work, a law |
| `ch21_day` | 21 | the program around it, which reads `input.txt` and prints what is in the drawer |
| `refused/ch21_first_invariant` | 21 | the same till with an invariant that does not say how the lines are counted |
| `appb_corners` | B | `prove!`, signed numbers, a named `impl`, `MaybeNan`, `#[partial]` |
| `refused/appb_float` | B | a division of floats whose result may be NaN |

[`gate.sh`](gate.sh) hands a folder like those of Chapter 20 to `ch20_claim`. [`mutants.sh`](mutants.sh) changes a
crate in one place after the other, as its `mutants.txt` says, and prints what refuses each change (Chapter 21).

```sh
docker/rattle.sh                                 # once: a container with the compiler
python3 tools/run_examples.py --kind rattle
```

In that container, `./check.sh verify ch02_max` proves one program, makes a verdict and runs it.
[`check.sh`](check.sh) says at its top what else it can do. The compiler has to be built
first, see [`docker/README.md`](../../docker/README.md). The book's AnTT library `code/antt/src` is
given to every crate as the library `book`.
