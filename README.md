# Code That Carries Its Proof

*Dependent Types, Contracts and Proofs for Code Written by Machines*

by Luciano Di Cocco

More and more code is written by language models, faster than anyone can read it. In
December 2026 Anthropic published **Rattle**, an experimental language that extends Rust
with contracts and machine-checked proofs, so that a person reads a short statement and a
program checks that the code meets it. Rattle may never become a language that you use. The
ideas in it are older, and will outlast it.

This book explains those ideas to Rust programmers: dependent types, contracts and models,
linear types, separation logic, proof assistants and what they trust. It uses Rattle and its
proof language **AnTT** as the case study, and compares them with **Lean 4** throughout. It
assumes that you have met type theory and Lean before, for example in
[*Types, Proofs and Ownership*](https://github.com/ldicocco/types-proofs-ownership), and
explains again what matters here.

> **First complete edition, December 2026.** All chapters and appendices are written. Rattle is young and changes
> quickly, so everything here is pinned to one commit of it. Corrections are welcome.

- **Read the whole book:** the PDF of the [latest release](https://github.com/ldicocco/Code-That-Carries-Its-Proof/releases/latest),
  or [`book/Code-That-Carries-Its-Proof.pdf`](book/Code-That-Carries-Its-Proof.pdf) with the corrections made since
- **Read chapter by chapter:** Markdown in [`book/chapters/`](book/chapters/)
- **Run the code:** [`code/`](code/), with Docker images in [`docker/`](docker/)

## Contents

<!-- toc:start -->
[Preface](book/chapters/00-preface.md)


**Part I — Why Proofs, Why Now**

| | Chapter | Status |
|---|---|---|
| 1 | [The Checker Problem](book/chapters/01-checker-problem.md) | verified |
| 2 | [Rattle in One Sitting](book/chapters/02-rattle-in-one-sitting.md) | verified |
| 3 | [Propositions as Types, Again](book/chapters/03-propositions-as-types.md) | verified |
| 4 | [AnTT for Lean Readers](book/chapters/04-antt-for-lean-readers.md) | verified |

**Part II — Dependent Types for Working Programs**

| | Chapter | Status |
|---|---|---|
| 5 | [Types That Mention Values](book/chapters/05-types-that-mention-values.md) | verified |
| 6 | [Equality and Computation](book/chapters/06-equality-and-computation.md) | verified |
| 7 | [Values and Their Models](book/chapters/07-values-and-models.md) | verified |
| 8 | [Contracts and Operators](book/chapters/08-contracts-and-operators.md) | verified |
| 9 | [Invariants, Ghosts and Laws](book/chapters/09-invariants-ghosts-laws.md) | verified |

**Part III — Ownership as Logic, Extended**

| | Chapter | Status |
|---|---|---|
| 10 | [Linear by Default](book/chapters/10-linear-by-default.md) | verified |
| 11 | [Loops, Measures and Termination](book/chapters/11-loops-and-termination.md) | verified |
| 12 | [Unsafe Code and Separation Logic](book/chapters/12-unsafe-and-separation-logic.md) | verified |
| 13 | [Concurrency, Effects and IO](book/chapters/13-concurrency-effects-io.md) | verified |

**Part IV — The Proof Machinery, Against Lean 4**

| | Chapter | Status |
|---|---|---|
| 14 | [Two Kernels, Two Theories](book/chapters/14-two-kernels.md) | verified |
| 15 | [Automation](book/chapters/15-automation.md) | verified |
| 16 | [One Theorem, Three Ways](book/chapters/16-one-theorem-three-ways.md) | verified |
| 17 | [Verifying Rust in Place](book/chapters/17-verifying-rust-in-place.md) | verified |
| 18 | [From MIR to Bytes](book/chapters/18-from-mir-to-bytes.md) | verified |

**Part V — Specifications, Trust and Agents**

| | Chapter | Status |
|---|---|---|
| 19 | [What the Proof Does Not Say](book/chapters/19-what-the-proof-does-not-say.md) | verified |
| 20 | [Agents That Prove](book/chapters/20-agents-that-prove.md) | verified |
| 21 | [Capstone: a Till with a Proof](book/chapters/21-capstone.md) | verified |
| 22 | [What Should Survive](book/chapters/22-what-should-survive.md) | verified |

**Appendices**

| | Chapter | Status |
|---|---|---|
| A | [Setting Up](book/chapters/A-setup.md) | verified |
| B | [Rattle for Rust Programmers](book/chapters/B-rattle-for-rust.md) | verified |
| C | [An AnTT, Lean and Rust Dictionary](book/chapters/C-dictionary.md) | verified |
| D | [Tactics Side by Side](book/chapters/D-tactics.md) | verified |
| E | [Reading Goals and Refusals](book/chapters/E-goals-and-refusals.md) | verified |
| F | [What Each Toolchain Trusts](book/chapters/F-trusted-base.md) | verified |
| G | [Concordance with Types, Proofs and Ownership](book/chapters/G-concordance.md) | verified |
| H | [Glossary](book/chapters/H-glossary.md) | verified |
| I | [Sources and Further Reading](book/chapters/I-sources.md) | verified |
<!-- toc:end -->

## Running the code

The book is pinned to Rattle commit `3237c14` (which contains AnTT), Lean 4.34.1 without
Mathlib, and Rust 1.100.1.

| Folder | Content | Needs |
|---|---|---|
| [`code/lean/`](code/lean/) | Lean proofs | [elan](https://github.com/leanprover/elan) |
| [`code/rust/`](code/rust/) | Rust examples, standard library only | [rustup](https://rustup.rs) |
| [`code/antt/`](code/antt/) | AnTT proofs, and files that AnTT must refuse | the `workbench` image |
| [`code/verifiers/`](code/verifiers/) | one function for Kani, Verus, Creusot and Aeneas | the `verifiers` image |
| [`code/rattle/`](code/rattle/) | Rattle crates, and crates that must be refused | the compiler, built once from source in about four hours |

Lean, Rust and AnTT run natively on x86-64 and arm64, Macs with Apple silicon included.
AnTT has no binary releases, so its image is compiled from source once, in about 12 minutes on
a recent Mac:

```sh
docker build --target workbench -t rattle-book/workbench docker
python3 tools/run_examples.py                 # everything
python3 tools/run_examples.py --only ch03     # one chapter
```

The harness runs every program and every proof, and compares outputs and error messages with
the ones printed in the book. Appendix A of the book and [`docker/README.md`](docker/README.md)
have the details, including the bootstrap of the Rattle compiler.

## Building the book

Needs Python 3.11, [pandoc](https://pandoc.org), [Typst](https://typst.app) and Graphviz. The
PDF uses fonts that come with macOS and falls back to the fonts in `book/fonts/`.

```sh
python3 tools/build_book.py check    # includes, anchors, references, status lines
python3 tools/build_book.py all      # diagrams, Markdown, README, PDF
```

[`tools/AUTHORING.md`](tools/AUTHORING.md) has the conventions of the book, and
[`tools/SKETCHES.md`](tools/SKETCHES.md) those of its sketches.

## License

The text and the diagrams are licensed under
[CC BY-NC-SA 4.0](LICENSE-CC-BY-NC-SA), the code under [MIT](LICENSE-MIT) or
[Apache 2.0](LICENSE-APACHE), at your option. Short excerpts from Rattle's repository are
Copyright 2026 Anthropic PBC, Apache 2.0, and marked as such. This is an independent work,
not affiliated with or endorsed by Anthropic, the Lean FRO or the Rust Foundation.
