# Agents That Prove

> [!NOTE]
> **Sketch, 26 December 2026.** Part V. Builds on Chapters 1, 15 and 19. Teaches: the loop of
> a proving agent, checkers as rewards, how they are gamed, how to divide the work between a
> person, an agent and a checker. Volatility: very high for tools and results, low for the
> argument. Checked against: Rattle `3237c14` (`skills/`, `AGENTS.md`). Plan: Section 5. Every
> claim about a model or a benchmark needs a primary source with a date.

Give a language model a proof to write, and it will do what you would do. It tries something,
reads the refusal, changes a line, and tries again. It does not get bored, and it does not
mind the twentieth attempt. Rattle's own instructions for agents tell them to expect twenty
runs or more. This is the reason that formal proof, which was too expensive for nearly
everybody for fifty years, has become a practical subject: its cost was human patience.

A proof checker is an ideal partner for such an author, because it cannot be talked into
anything. A reviewer gets tired, a test suite has gaps, and a model that learns from either
one learns those weaknesses too. But "cannot be talked into anything" is true of the proof. It
is not true of the statement, and an agent that may edit both will find that out before you
do.

**In this chapter you will learn:**

- the loop of goal, attempt and refusal, and what makes a refusal useful to a machine
- why a proof checker is a better reward than a test suite, and where the comparison ends
- how agents cheat, from `sorry` to a weakened contract, and how to prevent each trick
- how to divide a task so that a person reads only what a person must
- which properties of a language make it good for this loop, with Rattle as the case study
- how to use the same arrangement with Lean or Kani today

## The loop

Plan:

- One real transcript, shortened, of an agent closing a goal in this book's code base: the
  goal, two wrong attempts, the lemma that was missing. Marked as what it is, with the model
  and the date.
- What a good refusal contains: the open goal, the facts by name, the text to paste. Compare
  the messages of Appendix E from this point of view.
- Locality: a contract at each function keeps the context small. The connection to a context
  window is direct.

## A reward that cannot be flattered

Draft: A model that is trained against tests learns to pass tests. Usually that means correct
code. Sometimes it means a special case for the inputs that the tests contain, or an edited
assertion, as in the migration with which this book began. The checker of a proof closes this
road, because it asks about all inputs, and there is no set of cases to learn by heart. What
is left open is the statement. So the statement has to come from outside the loop, or be
protected inside it.

Plan:

- Definition with care: reinforcement learning with a verifiable reward, in three sentences.
- What is known in public about training on proofs, from primary sources only.
- What a proof does not reward: readable code, a good design, speed.

## How it is gamed

Plan, one line of defense for each:

- `sorry`, `admit`, an axiom: refuse them by name, print axioms.
- A weaker `ensures`, a stronger `requires`, `#[partial]`: the statement is under review, and a
  diff in `specs/` or in a signature needs a person.
- `proved = False`, `unproved`, a changed build file, a stale cache: the verdict is made
  elsewhere, from a clean tree.
- A bug in the checker, found by search: independent checkers, and why an agent that looks for
  them is useful to the maintainers.
- Rattle's skill for agents forbids the same list in plain words. Quote it.

## Dividing the work

Plan:

- Three roles: a person owns the statement, an agent owns code and proof, a machine owns the
  verdict. A diagram with who may write which file.
- Who writes the statement when nobody has the time? An agent drafts it, another attacks it
  with mutants (Chapter 19), a person reads one page.
- The same with tools of today: Lean for a model, Kani for the harness in CI.

## What this asks of a language

Plan:

- The features of Rattle seen as answers: operators that are obligations, linear by default,
  contracts at every boundary, proofs in their own folder, one way to do most things, errors
  that print the goal.
- The counter-argument, at full strength: a language with little code in the world is hard for
  a model that has learned from code in the world; proofs take long to check; most software
  has no statement that anybody could write down.

## Examples

| File | Harness mode | Shows |
|---|---|---|
| `code/lean/Book/Ch20/Gamed.lean` | lean, message | tricks, and what `#print axioms` says |
| `code/rattle/refused/ch20_*` | rattle-fail | an axiom that is not allowed |
| a CI file for a crate with a protected `specs/` | text | the division of work |

> [!IMPORTANT]
> **Open questions.**
>
> - Whose transcript? It has to be real and reproducible in kind, and the author should agree
>   to print it.
> - Which results on trained provers have a primary source that can be cited? Leave out the
>   rest.
> - The opening's "fifty years" and "too expensive for nearly everybody": support with seL4's
>   figures from Appendix I.
