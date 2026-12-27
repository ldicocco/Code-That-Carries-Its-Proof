# Preface

On 17 December 2026 Anthropic published Rattle, a programming language that looks like Rust
and in which a function can state what it guarantees. The compiler then demands a proof. Its
authors call it a research preview. They do not maintain it, they advise against using it in
production, and it is unlikely ever to become the language in which you write your next
service.

This book is about it all the same, because of the question that it tries to answer. More
and more code is written by language models, faster than anyone can read it. Reading was our
last line of defense, and it does not scale. Rattle's answer is that a person should read a
short statement of what the code does, and a program should check a proof that the code does
it. Whether or not this particular language survives, that answer deserves to be understood,
with its costs and its limits.

## What the book teaches

The ideas are older than Rattle, and they fit together well enough to be learned as one
subject:

- **Dependent types**, types that can mention values. They turn "the shares add up to the
  total" from a comment into something that a type checker can check.
- **Contracts and models**: how a statement about a list of natural numbers can be a
  statement about a `Vec<u32>` in memory.
- **Ownership as logic**: why the borrow checker's work makes proofs about programs so much
  easier, and what linear types add to Rust's affine ones.
- **Proof assistants**: what a kernel is, what a tactic does, and how AnTT, which was built
  for Rattle, differs from Lean 4, which you may have met.
- **Trust**: what is still assumed when a proof has been checked, and how a true theorem can
  be useless.

One small example goes through the whole book: a till that splits bills, redeems vouchers
and prints receipts. You will see the same function tested, specified, proved in Lean, proved
in AnTT and finally carried by a Rattle crate.

## Who it is for

You use Rust. You know ownership, traits and generics, and you do not need them explained.

You have met type theory before, in *Types, Proofs and Ownership* or in another way, and you
remember the outline better than the details. This book does not assume the details. Where an
idea matters, it is explained again, and Appendix G points to the chapter of the earlier book
that has the long version. We call that book **TPO**.

You have seen some Lean, perhaps written a few proofs, and you are not fluent. Every Lean
proof in the book is walked through. Of AnTT you know nothing, like nearly everyone.

## How to read it

Part I is for everybody. It says what the problem is, shows Rattle once from end to end, and
refreshes the idea of propositions as types. Part II is about dependent types and contracts,
and Part III about ownership, loops and memory. Part IV opens the machinery and compares it
with Lean's. Part V returns to people and models: how specifications go wrong, how agents
write proofs, and what is worth keeping.

If you want to write proofs, read in order. If you want to decide whether any of this is for
your team, read Part I, then Chapters 8, 17, 19 and 22.

Every listing that claims to work comes from a file that was checked by the real tool, and
every message is the one that the tool printed. The repository has all of them, and Docker
images in which they run, also on a Mac with Apple silicon (Appendix A). Where the book
quotes Rattle's documentation instead, it says so.

> [!NOTE]
> **The state of this edition.** All chapters are written, and what they claim has been run at the commit that
> Appendix A names. What has not been tried is said where it matters: Appendix A lists the machines, and Appendix F
> what a verdict of this book rests on.

## A word about dates

Rattle was nine days old when this book was begun. Forks appeared within hours, and some of
what is written here about the state of the tools will be out of date when you read it. The
book therefore pins every tool to a version, and it separates, as well as it can, the idea
from the implementation. If you find that a message looks different on your machine, compare
the versions first.
