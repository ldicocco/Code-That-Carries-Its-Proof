# Chapter sketches

Every chapter of the first edition is written, and `sketches/src/` is empty. This is how it works for a new one.

While a chapter is planned, it has a sketch: a short plan of the chapter,
with draft prose where the content can already be defined. The sketches follow
`planning/book-plan.md`, which holds the decisions, the pins and the trials. When a sketch
and the plan disagree, the plan wins.

When a chapter is written, its source goes to `book/src/` under the same file name. Until
then the PDF uses its sketch, with "Sketch" beside its number, a "Not written yet" notice
under its title, and its title in gray in the contents. So the PDF always has every
chapter, and a chapter replaces its sketch as soon as its source exists. Delete the sketch
when the chapter is marked as verified.

Appendices have no sketches. Each has a first version from the start, marked as a draft,
and grows with the chapters.

```sh
python3 tools/build_book.py pdf             # the book, sketches included
python3 tools/build_book.py pdf --only 13   # preview one sketch in book/.build/
```

## What a sketch contains

1. **A card**, a NOTE callout that starts with **Sketch, <date>.**: the part and the
   chapter's place in it, the chapters it builds on, what it teaches, the chapters of
   *Types, Proofs and Ownership* (TPO) that it takes up again, its **volatility** (how
   likely a new release is to change it), the versions it was checked against, and the
   sections of the plan that it follows.
2. **An opening** of two to four paragraphs of draft prose, in the book's voice, that
   starts from something the reader has met.
3. **"In this chapter you will learn:"** with a list.
4. **Sections** in the order the chapter will have them. A section is *draft prose*
   (starting with "Draft:"), meant to survive into the chapter, or *a plan* (starting with
   "Plan:"), a list of what it will say. Draft only what can already be defined.
5. **Examples**: a table with each file, its harness mode and what it shows.
6. **Open questions**, an IMPORTANT callout: what to verify before writing, and what
   could go wrong. This part is planning, not book text.

## Conventions

- Voice as in [`AUTHORING.md`](AUTHORING.md).
- No code that claims to work. Fragments that show a shape are fenced as
  ```` ```rattle,ignore ````, and come from the documentation of the pinned release or are
  marked "(check)". A sketch has no `{{#include}}`.
- Facts about a tool, a paper or a number only with a source that was read, or as an open
  question.
