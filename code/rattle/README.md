# Rattle crates

One folder for each crate. Those in `refused/` must be refused, and the harness checks for which
goal. `output/` has what the compiler printed, written by the harness.

| Crate | Chapter | What it shows |
|---|---|---|
| `ch16_split` | 16 | the bill, split in place; its contract uses `Fair` from `code/antt/src/Ch16.antt` |
| `ch16_bill` | 16 | a program that calls it |
| `refused/ch16_naive` | 16 | the remainder is lost: the goal `fair` stays open |
| `refused/ch16_no_limit` | 16 | no limit on the number of guests: a conversion may lose bits |

```sh
docker/rattle.sh                                 # once: a container with the compiler
python3 tools/run_examples.py --kind rattle
```

[`check.sh`](check.sh) says at its top how to run one crate by hand. The compiler has to be built
first, see [`docker/README.md`](../../docker/README.md). The book's AnTT library `code/antt/src` is
given to every crate as the library `book`.
