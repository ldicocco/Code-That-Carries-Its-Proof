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
| `ch16_split` | 16 | the bill, split in place; its contract uses `Fair` from `code/antt/src/Ch16.antt` |
| `ch16_bill` | 16 | a program that calls it |
| `refused/ch16_naive` | 16 | the remainder is lost: the goal `fair` stays open |
| `refused/ch16_no_limit` | 16 | no limit on the number of guests: a conversion may lose bits |

```sh
docker/rattle.sh                                 # once: a container with the compiler
python3 tools/run_examples.py --kind rattle
```

In that container, `./check.sh verify ch02_max` proves one program, makes a verdict and runs it.
[`check.sh`](check.sh) says at its top what else it can do. The compiler has to be built
first, see [`docker/README.md`](../../docker/README.md). The book's AnTT library `code/antt/src` is
given to every crate as the library `book`.
