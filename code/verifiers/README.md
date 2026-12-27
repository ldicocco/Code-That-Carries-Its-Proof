# Chapter 17: one function, four verifiers

| Folder | What it is |
|---|---|
| `till/` | the crate itself, ordinary Rust. `src/proofs.rs` has the harnesses for Kani |
| `discount/` | Chapter 22: one small function, before and after an afternoon with Kani |
| `verus/` | the same function with contract and hints for Verus; `view.rs` is Chapter 7's till |
| `creusot/` | the same for Creusot; `src/last.rs` returns a borrow |
| `aeneas/` | `Till.lean`, which Aeneas generates from `till/`, and `SplitFair.lean`, the proof |
| `*/refused/` | versions that the tool must refuse |
| `output/` | what each case prints, written by `tools/run_examples.py --bless` |

`check.sh` runs one case in the image `rattle-book/verifiers` (see `docker/README.md`), and
`tools/run_examples.py --kind verifier` runs all of them and compares the outputs.

- After a change to `till/src/lib.rs`, `Till.lean` has to be made again, even if only a line
  number has moved: `check.sh aeneas translate` shows the difference.
- `aeneas/SplitFair.lean` imports Chapter 1's own file, `code/lean/Book/Ch01/Split.lean`, compiled
  with Aeneas's version of Lean. The last lines of that file, which list the axioms, are left out,
  because the newer `omega` uses one more.
- `creusot/why3find.json` is the configuration that `cargo creusot new` writes, without CVC4, for
  which there is no program for arm64 Linux.
- Witnesses of Kani and the messages of a refusal belong to these versions. With others, expect
  other numbers. The witnesses were recorded on arm64, and on x86-64 the same Kani finds another
  one for `naive_into`. There, the harness compares everything except these values.
