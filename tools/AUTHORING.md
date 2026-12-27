# Authoring guide — *Code That Carries Its Proof*

The conventions of the book. Follow them when you write, fix or update a chapter. The
README explains how to build the book and run its code. Every chapter is written; if you add
one, [`SKETCHES.md`](SKETCHES.md) describes how to plan it first.

## 1. The reader and the tone

- The reader **uses Rust** and needs no explanation of ownership, traits or generics.
- The reader **has met type theory and Lean before**, in *Types, Proofs and Ownership*
  (TPO) or elsewhere, remembers the outline, and is not fluent. Explain again every idea
  that the argument rests on, briefly, and point to TPO for the long version: "TPO,
  Chapter 31", "TPO, Appendix D". A chapter must be readable without the other book open.
- The reader knows **nothing of AnTT, Rattle or separation logic**.
- **Why before how.** Say what problem a feature solves before you show it. Prefer one
  example worked out completely to three that are sketched.
- Address the reader as "you", and use "we" for what we do together. No "I", except in the
  section "A personal view" of Chapter 22. American
  spelling. No hype, no emojis, no exclamation marks. Few callouts.
- **Rattle is a case study, not a recommendation.** Its authors call it a research preview.
  Say what is an idea and what is a detail of this implementation.
- **Fair comparisons.** Say what each system does better. Where a claim about a system
  comes from its own authors, say so.

## 2. What must be true

- **Every listing that claims to work is included from a file that was run.** Every message
  and every output is a snapshot written by `run_examples.py --bless`, never typed.
- **Never paper over what fails.** No `sorry`, no hole, no axiom that the text does not
  mention. If something does not work, say so, with the message.
- **Pins.** The book describes exactly the versions of the plan's table. A quotation from
  Rattle's documentation names the pinned commit where it matters.
- **Numbers and history need a source** that was read, listed in Appendix I. Measured times
  name the machine.
- The first line of a chapter or an appendix is its status:

  ```
  <!-- verified: rattle 3237c14 -->   every listing was run at that revision
  <!-- draft: rattle 3237c14 -->      some listing or claim was not run yet
  ```

  A draft has a NOTE callout, **Draft.**, that says what is missing.
- Text and code from Rattle's repository is short, marked as theirs, and keeps to its
  license (Apache 2.0). Code from articles or other books is not copied.
- Examples are neutral: a restaurant's till. Nothing that resembles an employer's product.

## 3. The shape of a chapter

1. The status line, then the title as the only `#` heading.
2. An opening of two to five paragraphs, without a heading: a situation the reader knows,
   the question it raises, what the chapter does about it.
3. **In this chapter you will learn:** with four to seven points.
4. Sections (`##`) and, sparingly, subsections (`###`). No deeper levels.
5. Often a "Putting it together" section, with one example that uses all of the chapter.
6. `## Common confusions`: mistakes that readers really make, each with its answer.
7. `## Summary`: five to eight sentences or points.
8. `## Exercises`: four to six, from routine to open, each with a *Hint:*.

A chapter has 5,000 to 8,000 words. The comparisons with Lean stand where the idea is
explained, and not in a section of their own at the end.

## 4. Markup

- mdBook-style Markdown. `{{#include ../../code/lean/Book/Ch01/Split.lean:split}}` inserts
  the lines between `ANCHOR: split` and `ANCHOR_END: split`.
- Fences: `rust`, `rattle`, `antt`, `lean`, `sh`, `text`. An illustrative fragment that is
  not run is marked `,ignore`, and the text says that it is a fragment.
- Callouts: `> [!NOTE]`, `> [!TIP]`, `> [!IMPORTANT]`, `> [!WARNING]`.
- Math between `$` signs, for statements that belong to no language.
- Code lines have at most about 90 characters, or the PDF wraps them.
- Diagrams are Graphviz files in `book/diagrams/`, rendered to `book/images/`.
- "Chapter 7" and "Appendix D" are checked references to this book. References to the other
  book always carry its name.

## 5. Code

- **Lean:** `code/lean/Book/ChNN/`, no Mathlib, no messages. Outputs in `#guard_msgs`.
- **AnTT:** `code/antt/src/ChNN.antt`, without holes; refused files in
  `code/antt/messages/src/`. Import from `Prim.Native.Nat` and `native.List`, as contracts do.
- **Rust:** `code/rust/examples/chNN_*.rs`, idiomatic and free of clippy warnings;
  programs that rustc must refuse in `code/rust/compile_fail/`.
- **Rattle:** one crate for each example under `code/rattle/`; crates that must be refused
  under `code/rattle/refused/`.
- A file starts with a comment that names its chapter and its purpose.

## 6. Before a chapter is marked as verified

1. `python3 tools/run_examples.py --only chNN` passes.
2. `python3 tools/build_book.py check` reports no error.
3. You have looked at the chapter's pages in the PDF.
4. Every exercise has been solved once, and its hint helps.
5. New terms are in Appendix H, new tactics in Appendix D, new messages in Appendix E, new
   sources in Appendix I, and the concordance (Appendix G) has the chapter's row.
