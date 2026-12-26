# Capstone: a Till with a Proof

> [!NOTE]
> **Sketch, 26 December 2026.** Part V. Uses everything, above all Chapters 7 to 11 and 19.
> Builds one crate from its specification to an executable. Volatility: high. Checked
> against: Rattle `3237c14`; the crate waits for the compiler. Plan: Sections 5 and 6.

You have seen the parts of this program for twenty chapters: a bill that is split, a voucher
that may be used once, a receipt whose lines add up to its total. Here they become one small
program. It reads a day's sales, keeps the till, prints what is in it, and has a proof that no
cent was lost on the way.

The order of work is the point of the chapter. The specification comes first, and it is
reviewed and attacked before any code exists. Then come the types, since good types remove
most of what is left to prove. The code is written third, and it is the shortest part. The
proofs come last, and most of them you will not see, since they were found by a tactic or by
an agent, and nobody has to read them.

**In this chapter you will learn:**

- how to write a specification that a colleague without AnTT can review
- how to choose types and models so that few obligations remain
- how to divide a program into a proved core and a thin edge that does IO
- how to work through a list of open goals in a sensible order
- what the finished verdict covers, written as one honest page

## What the till must do

Plan:

- Half a page of requirements in English. Then each sentence becomes a definition or a
  clause, in a table with two columns, and the sentences that become nothing are kept in a
  third list ("not proved").
- `specs/Lib.antt`: `Sale`, `apply`, `run : List Sale → Till`, the sum law. About sixty lines.

## Attacking the statement

Plan:

- Examples run by `antt nf`. Mutants from Chapter 19. One hole found and mended on the page: a
  refund that was larger than the sale.

## Types that remove work

Plan:

- `Cents` with checked construction; `Voucher`, linear; `Receipt` with its ghost sum; `Till`
  seen as one number and a list.
- Count the obligations before and after each choice.

## The code

Plan:

- A core without IO and `#[total]`: `sell`, `split_into`, `redeem`, `close_day`.
- The edge: read numbers, call the core, print. It is `#[unconfined]`, or has an `always io`
  clause if Chapter 13's example turns out to be simple enough.

## The goals

Plan:

- The list as the compiler prints it, sorted: what the default tactic closed, what needed a
  lemma, what needed a better invariant. Numbers from the real build.
- The commit history as a story in five steps, each of which builds.

## The verdict, on one page

Draft: A verified program should come with a page that says what was verified. Ours has four
paragraphs. What is proved, in sentences that the owner of the restaurant understands. Under
which assumptions, with the versions of everything that was trusted. What was only tested,
such as the parser of the input file. And what is not covered: the disk, the clock, the
person at the till.

Plan: the page itself, as a template for the reader's own projects.

## Examples

| File | Harness mode | Shows |
|---|---|---|
| `code/rattle/till/` (library `core`, binary `till`) | rattle, run | the program |
| `code/rattle/refused/till_*` | rattle-fail | the mutants |
| `code/rust/examples/ch21_till.rs` | rust | the same program in Rust, for comparison |

> [!IMPORTANT]
> **Open questions.**
>
> - Size: aim at 300 lines of Rattle, 100 of specification. Does the proof stay within a build
>   that a reader can wait for under Rosetta?
> - Does parsing the input belong to the proof? Probably not in a first edition. Say so.
> - Keep it free of anything that resembles an employer's product.
