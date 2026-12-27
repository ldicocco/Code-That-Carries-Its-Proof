<!-- verified: rattle 3237c14 -->
# Appendix H · Glossary

Terms as this book uses them, with the chapter that introduces each.

**Abstraction function.** The function from a program's data to the mathematical value that they stand
for. In Rattle it is what an `impl Model` defines. (Chapter 7)

**Affine.** A value that may be used at most once. Rust's types are affine unless they are
`Copy`. In Rattle, a type is affine if it implements `Drop`. (Chapter 10)

**AnTT.** The proof assistant in which Rattle's contracts and proofs are written. It is a
dependent type theory of the cubical kind, with a syntax that follows Agda. (Chapter 4)

**Atom.** A term that a tactic treats as an unknown because it cannot look inside, such as a
product of two variables for `omega`. (Chapter 15)

**Axiom.** A statement that is taken for granted. Checkers list the axioms on which a
theorem rests, and you should read that list. (Chapters 1 and 14)

**Bounded model checking.** Unrolling the loops of a program up to a bound and asking a solver
whether any input makes an assertion fail. Complete up to the bound, and silent beyond it. (Chapter 17)

**Certificate.** Data that makes a claim easy to check without trusting its producer. A proof
is a certificate. (Chapter 1)

**Certified.** Said of a result that comes together with evidence of its properties, or of a
function that returns such a result. (Chapter 5)

**Confined.** Said of a function that does no input or output of its own. In Rattle this is the case
unless it is marked. (Chapter 13)

**Congruence closure.** A procedure that sorts terms into classes of equals, and merges the
results of calls whose arguments are in the same classes. (Chapter 15)

**Contract.** The statement attached to a function: what it requires of its caller and what
it ensures. In Rattle, both are types in AnTT. (Chapters 2 and 8)

**Contraction, weakening.** The rules of logic by which a hypothesis may be used twice, or not at all.
An affine type system refuses the first, a linear one both. (Chapter 10)

**Core and edge.** The division of a program into a part that computes and is proved, and a thin part that
reads and prints and is tested. (Chapter 21)

**Counterexample.** Values for which a statement does not hold. A tactic that fails may print some,
and nobody has checked them. (Chapters 1 and 2)

**Cubical type theory.** A type theory in which an equation is a path, a function from an
interval. It makes function extensionality a theorem. (Chapter 6)

**Data refinement.** Replacing an abstract type by a representation: an abstraction function, an invariant,
and a proof for each operation. (Chapter 9)

**De Bruijn criterion.** The design in which a proof assistant writes complete proofs that a small,
independent program can check. (Chapter 14)

**Deadlock.** A circle of threads, each of which waits for a lock that the next one holds. (Chapter 13)

**Decision procedure.** A program that answers every question of a certain form, with a proof or
a counterexample. (Chapter 15)

**Default tactic.** The tactic that Rattle tries on every goal for which a crate has no proof. A crate
names it in `proofs/Lib.antt`. (Chapter 2)

**Definitional equality.** Two terms are definitionally equal if the checker sees that they
compute to the same thing. No proof is needed. Compare *propositional equality*. (Chapter 6)

**Delivery.** In Chapter 20, code and proofs from an author whom you do not trust.

**Dependent type.** A type that mentions a value, such as the type of lists of length `n`.
(Chapters 1 and 5)

**Dialect.** One of the two ways in which Rattle reads source text: its own, where overflows and indices
are goals, and that of Rust, where they are checks at run time. (Chapter 2)

**Differential testing.** Feeding the same inputs to two implementations, or to a specification and
an implementation, and looking at the differences. (Chapter 19)

**Drop bomb.** A type whose destructor panics, so that a value that nobody has finished is noticed when the
program runs. In Rust it takes the place of a linear type. (Chapter 10)

**Elaborator.** The part of a proof assistant that turns what you write into terms that the
kernel checks. It fills in implicit arguments and runs tactics. (Chapter 14)

**Extraction.** Turning a program in one language into a model in another, about which
theorems are proved. Aeneas extracts Lean from Rust. (Chapter 17)

**Fairness.** The assumption that every thread that could run gets its turn at some time. (Chapter 13)

**Family.** A function from values to types, such as `Vect A`, which takes a length to the type
of the lists of that length. A predicate is a family too. (Chapter 5)

**Frame condition.** A clause that says what a function leaves as it is. (Chapter 7)

**Frame rule.** The rule of separation logic by which a proof about some memory stays valid
in the presence of any other memory. (Chapter 12)

**Front end.** The part of a compiler that reads the source text. In Rattle it also turns clauses into
propositions, so it decides what a theorem is about, and it is trusted. (Chapters 2 and 18)

**Fuel.** An argument that gets smaller with every turn and has no other purpose, so that a loop
ends by giving up. (Chapter 11)

**Gate.** A script that takes a delivery, puts it into a clean tree next to a statement of your own, and
makes the verdict there. (Chapter 20)

**Ghost.** Something that exists only in proofs and not when the program runs: a ghost field,
a ghost parameter, a ghost member of a trait. (Chapter 9)

**Ghost share.** A ghost that is owned in parts, such as a slip and its counterpart, so that a thread can
know something about data that others change. (Chapter 13)

**Goal.** A statement that remains to be proved, together with what is known. (Chapters 2 and 4)

**Harness.** For Kani, a function without arguments from which the checker starts, much like a test.
In this book also the script that runs all examples. (Chapter 17)

**Higher inductive type.** A data type that has constructors for equations between its values,
besides those for values. (Chapter 14)

**Hole.** A place in a proof, written `?`, that is not filled in. The checker answers with
its goal. (Chapter 4)

**Impredicative.** Said of a definition that quantifies over a collection to which it belongs
itself. Lean's `Prop` allows this, and AnTT does not. (Chapter 14)

**Index.** An argument of a data type that its constructors choose, such as the length in
`Vect A n`. An argument that is the same in all constructors is a **parameter**. (Chapter 5)

**Induction hypothesis.** The statement for a smaller case, used in the proof for a larger
one. In AnTT it is a recursive call. (Chapter 3)

**Instability.** The tendency of a proof by search to fail after a change that means nothing,
such as a new name. (Chapter 15)

**Invariant.** A fact that holds of every value of a type, before every round of a loop, or whenever a
lock is free. (Chapters 9, 11 and 13)

**Kernel.** The small part of a proof assistant that decides whether a term has a type.
Everything else may contain mistakes without making a false statement provable. (Chapter 14)

**Law.** A proposition that every implementation of a trait has to satisfy, such as that an order is
transitive. Rust states laws in the documentation, Rattle and Lean as members that need a proof.
Also a second statement about a specification, which tests it. (Chapters 9 and 21)

**Level.** A number for a lock. If every thread takes its locks in falling order, no deadlock is possible.
(Chapter 13)

**Linear.** A value that must be used exactly once. This is Rattle's default. It means "not lost
silently", and not "always used up in the end". (Chapter 10)

**Liveness property.** That something happens at some time, such as that a program ends. Compare *safety
property*. (Chapter 13)

**Lost update.** A change that disappears because another thread has read the value before and writes it
after. It needs no data race. (Chapter 13)

**Measure.** A natural number that gets smaller with each round of a loop or each recursive call,
which shows that it ends. Also called a variant, and in Rattle a size if it belongs to a function.
(Chapter 11)

**Mere proposition.** A type with at most one value. (Chapters 3 and 14)

**MIR.** The intermediate representation to which the compiler lowers source code, and about
which Rattle's proofs speak. Rattle's is similar to rustc's. (Chapter 18)

**Model.** The mathematical value that stands for a program's value in statements: a natural
number for a `u8`, a list for a `Vec`. Contracts see it and nothing else. (Chapter 7)

**Mutant.** A program with a mistake put in on purpose, to see whether the tests or the contract
notice. (Chapters 19 and 21)

**Obligation.** A statement that a tool requires you to prove, for example that an addition
does not overflow. (Chapter 8)

**Opaque.** Said of a definition that a proof cannot see through. In AnTT, definitions are
opaque unless they are marked. (Chapters 4 and 6)

**Partial correctness, total correctness.** Whether a contract says "if it returns, then" or "it returns,
and". In Rattle, `#[total]` makes the difference. (Chapter 8)

**Path.** What an equation is in AnTT: a function on a line with two ends, whose values at the ends
are the two sides. (Chapter 6)

**Points-to.** The assertion that somebody owns a place, and what the place holds, written `p ↦ v`.
(Chapter 12)

**Postcondition, precondition.** What a function ensures, and what it requires. (Chapter 8)

**Proof irrelevance.** The principle that any two proofs of a proposition are equal. Lean has
it by definition for `Prop`. (Chapters 3 and 14)

**Proof-carrying code.** Necula's idea that a program comes with a proof that the consumer
checks before running it. (Chapter 1)

**Prophecy.** A name for a value that will be known only later, such as what a `&mut` will hold when
its borrow ends. (Chapters 7 and 17)

**Proposition.** A statement that may or may not hold, read as the type of its evidence.
(Chapter 3)

**Propositional equality.** The statement, with a proof, that two terms are equal. (Chapter 6)

**Quotient.** A type in which values that are related count as equal, so that no function can
tell them apart. (Chapter 14)

**Rattle.** A programming language close to Rust whose functions carry contracts and whose
compiler checks proofs of them. (Chapter 2)

**Refinement.** The relation between a target program and its source in which every run of the
target is one that the source allows. It carries promises from the source to the target.
(Chapter 18)

**Refinement type.** A type together with a condition that its values satisfy. (Chapters 5
and 9)

**Reward hacking.** Meeting a goal by a way that its author did not mean, such as a special case for the
inputs of the tests. (Chapter 20)

**Safety.** The property of a program that it has no undefined behavior, whatever its input. It says
nothing about whether the results are right. (Chapter 2)

**Safety property.** That something never happens, such as a wrong output. In Rattle, `always` states one.
(Chapter 13)

**Schedule.** The order in which the steps of several threads take place. (Chapter 13)

**Separation logic.** A logic for programs with pointers in which a statement also says which
memory it speaks about. (Chapter 12)

**Share.** A part of a place that somebody owns. Any share is enough to read, and only the whole to
write. (Chapter 12)

**Small scope hypothesis.** The experience that most mistakes show in a small example. (Chapter 17)

**SMT solver.** An automatic prover for formulas with arithmetic, equality and arrays. Verus
and Creusot use one. (Chapter 17)

**Snapshot.** A ghost copy of a value at one moment, so that a later statement can mention it. In Rattle
`Seen<T>`. (Chapter 9)

**Stuck.** Said of a computation that cannot go on because it waits for the value of a variable.
(Chapter 6)

**Tactic.** A procedure that searches for a proof. (Chapters 4 and 15)

**Total.** Said of a function that returns a value for every argument: it ends and does not
panic. (Chapters 3 and 8)

**Translation validation.** Checking after each run of a compiler that its output means the same as
its input, in place of a proof about the compiler. (Chapter 18)

**Transport.** Carrying a value along an equation between types or between the values that a
type mentions. (Chapter 6)

**Trigger.** The pattern that tells a solver for which terms to use a statement about "all".
(Chapter 15)

**Triple.** A precondition, a program and a postcondition, and the claim that the program leads from
one to the other. (Chapter 12)

**Truncation.** The type `∥ A ∥₁`, which says that `A` has a value without telling which.
(Chapter 3)

**Trusted base.** Everything that has to be right for a verdict to mean what it says.
(Chapters 14 and 18, Appendix F)

**Univalence.** The principle that types with an invertible map between them are equal. AnTT
has it as a theorem that computes. (Chapter 14)

**Vacuous.** Said of a statement that holds because its condition is never met. (Chapter 19)

**Verdict.** What a checker says about a program or a library: accepted, refused, or not
decided within the limits. In Rattle also the last step of a build, which joins the theorems of all
crates and covers the bytes of the executable. (Chapter 2)

**View.** What Verus and Creusot call a model. (Chapters 7 and 17)

**Weakest precondition.** The least that must be true before a program so that it ends and a given
statement holds afterward. A function from programs and statements to propositions. (Chapter 8)
