<!-- verified: rattle 3237c14 -->
# Chapter 20 · Agents That Prove

Give a language model a proof to write, and it does what you would do. It tries something, reads the
refusal, changes a line, and tries again. It does not get bored, and it does not mind the twentieth
attempt. Formal proof was too expensive for nearly everybody for fifty years, and most of the
price was human patience.

In October 2026 Anthropic's red team and the company Theorem published what this can look like at scale.
In a few weeks, Claude had proved for 239 entry points of 123 open-source libraries that no input below
64 MB makes them crash. The proofs have about 180 million lines, and "virtually none of it needs to be
manually reviewed", since a checker has read them. You may remember the proportions of seL4 from
Chapter 1. This is another world.

But read the footnotes of that post, too. When a program had a bug, the model was allowed to repair it.
The authors add: "Claude could make any theorem provable by rewriting the program into one that
trivially never crashes." So they penalized every change to a program, and read those that were made.
That is the other half of our subject. A proof checker cannot be talked into anything. That is true of
the proof. It is not true of the statement, and an agent that may change both will find that out
before you do.

This chapter puts an agent to work on a function of our till, and then tries to cheat it. You will see
that the defense is not a clever filter. It is a decision about who may write which file.

**In this chapter you will learn:**

- how an agent works through a goal, on two recorded runs
- why a proof checker is a better teacher than a test suite, and where the comparison ends
- how a proof is faked: five deliveries that a compiler accepts, and what refuses them
- how to build a gate that takes code and proofs from somebody whom you do not trust
- what is left for a person, and how to keep it small
- which properties of a language help, and the best arguments against all this

## The loop

Here is the task. The till counts the payments of an evening. As soon as the drawer holds more than its
limit, somebody has to carry money to the safe. After how many payments is that?

```rattle
/// After how many payments does the drawer hold more than the limit, for the first time?
/// Then somebody has to carry money to the safe.
#[total]
fn payments_until_full(payments: &[u32], limit: u32) -> Option<usize>
    ensures full { (n : ℕ) → result ≡ Some n → limit < sum (take n payments.now) }
    ensures first { (n m : ℕ) → result ≡ Some n → m < n → sum (take m payments.now) ≤ limit }
    ensures never { result ≡ None → sum payments.now ≤ limit }
{
    ch20_drawer::payments_until_full(payments, limit)
}
```

The contract has three clauses. If there is an answer, the drawer is over the limit then (`full`), and it
never was before (`first`). If there is none, the whole evening fits (`never`). The body is one call into
another crate, `ch20_drawer`, which does not exist yet. That crate is the agent's.

We gave this task to two models on 27 December 2026. Both had Rattle's documentation, which includes a guide
for agents, and a command that hands their folder to a gate and prints the answer. Both were told
which folder they may change. All that follows is in the repository of this book, and the harness has checked it again.

### One attempt

The first was Claude Opus 5.6. Its first attempt was accepted, about a minute and a half after
it got the task. This is the body:

```rattle
{
    // What still fits. Counting down from the limit can't overflow, unlike a running total.
    let mut room = limit;
    for i in 0..payments.len() {
        let payment = payments[i];
        if payment > room {
            return Some(i + 1);
        }
        room -= payment;
    }
    None
}
```

Most of us would add up a total. The total needs a larger type, or somebody has to show that it fits. This
function counts down what is left of the limit, and there is nothing that could overflow. The invariant says
the same as the comment:

```antt
-- What the drawer holds and what still fits make up the limit, and it was never too full on the way.
abbrev pub payments_until_full {𝓁} : payments_until_full-given {𝓁, _}
payments_until_full = record {
  loop-i = λ now.
      (sum (take now.i now.payments.now) + now.room ≡ now.limit)
      × ((m : ℕ) → m ≤ now.i → sum (take m now.payments.now) ≤ now.limit);
}
```

One lemma was missing. The first `i + 1` payments add up to the first `i`, and one more:

```antt
-- One more payment adds its amount.
pub sum_next : (list : List ℕ) (i : ℕ) {x : ℕ}
    → get_elem? list i ≡ Some x → sum (take (i + 1) list) ≡ sum (take i list) + x
unfolding sum
sum_next list i {x} found = ap sum (take_next list i found) ∙ sum_append (take i list) [ x ] ∙ omega

pub ruleset default_tactic = (auto, sum_none, sum_next, take-length)
```

The last line adds the lemmas to the default tactic, which proves the rest. If you have worked through
Chapter 11, you could have written this. It would have taken you longer than a minute and a half.

### Twelve attempts

The second was Claude Haiku 5.5, a smaller and faster model. It needed twelve attempts, and less than six
minutes from the first to the last, and it teaches us more. This is its first body, and also its last. It never had to change it:

```rattle
    let mut total: u64 = 0;
    let mut count: usize = 0;
    for &p in payments {
        total += u64::from(p);
        count += 1;
        if total > u64::from(limit) {
            return Some(count);
        }
    }
    None
}
```

It is the loop that most of us would write, and it is correct. The gate refused it. Among the goals were these:

```text
goal overflow_add-total, line 15 : (loop-p.total + from.result) < (2 ^ 64)
goal overflow_add-count, line 16 : (loop-p.count + 1) < (address_space target)
```

Can the total overflow? Not here, because the loop stops at the limit. But nobody had said so, and the answer
names what is missing: "each loop's invariant is ⊤ until Invariants.antt gives these". `⊤` is the statement that is
always true and says nothing. Twenty seconds later there was an invariant. After one more refusal, for operators
that had not been imported, it read:

```antt
abbrev pub payments_until_full {𝓁} : payments_until_full-given {𝓁, _}
payments_until_full = record {
  loop-p = λ now. (now.total ≡ sum (take now.count now.payments.now))
    × (now.total ≤ now.limit)
    × (now.p-iterator ≡ drop now.count now.payments.now)
    × ((m : ℕ) → m < now.count → sum (take m now.payments.now) ≤ now.limit);
}
```

Both overflow goals had disappeared, and the invariant was never touched again. The third attempt was the last one
with a new idea about the program. The other nine were about the proof: a lemma,
an import in the wrong place, a projection `inv.1.1.0` that has to be `inv.2`, an equation
the wrong way around. The eleventh answer is a good example of what helps:

```text
error: write the line `unfolding sum` under the signature, as its one such line: a trial run with it got past this refusal; list a lemma about the terms that it did not look into, or the instance that you need, `grind (h a)`
   --> ch20_drawer/proofs/Lib.antt:104:3
    |
104 |   grind (whole, sum_append, inv.0, inv.1)
    |   ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
```

The checker has not only refused. It has tried a remedy by itself and seen that it leads further. Below
these lines it says what the search did not look into, and gives values for which the goal
would fail, as far as the search could see: a sum of 1 and a limit of 0. The next attempt did what the line
says, added two small steps, and was accepted.

The two proofs have 35 lines and 127 lines. The gate does not mind.

### What the loop needs

Neither agent needed a diagram of the system, the till's other functions, or a person to ask. They had a contract, a
list of open goals with the facts that are known at each, and a verdict after about ten seconds. The guide for agents that comes with
Rattle says "expect twenty runs or more". When one run costs nothing but time, that is a plan and not a
warning.

Chapter 15 left a question open: does a model work better with scripts or with terms? In a script, each
command shows the state after it, but you have to go through the states in their order. A run of Rattle answers all at once.
Attempt 7 got back six errors at once, and after attempt 8 there were two. For somebody who
pays by the run, this counts. The price is the length of an answer, 53 lines for the first attempt, and many of these
lines are wide. We can't decide the question with two runs, and we have not found a study that does.

### What the runs do not show

Two runs are an anecdote. We chose the task so that it fits on a page, and we had a solution in mind. And
this was our second task. The first was to reverse a list of orders in place, and it would have made a
nice loop. The larger model called `orders.reverse()`, which is in Rattle's library with a contract, and was done.
Nothing in the statement forbids that, and nobody should. But it is worth noticing: **an agent solves the
task that you have written, not the one that you had in mind.** Here it was the better solution. The next
section is about the other cases.

## A teacher that cannot be flattered

A language model can be trained on the answers of a checker. It produces many attempts, a program
decides which of them are good, and the model is changed so that attempts of that kind become more
likely. This is reinforcement learning with a reward that can be verified. For ordinary code the
program that decides is a test suite. For proofs it is a proof checker. DeepMind said of its
AlphaProof in 2024: "Each proof that was found and verified is used to reinforce AlphaProof's language
model".

Whoever is rewarded for passing tests learns to pass tests. Usually that means correct code. How often
it means something else has been measured. In October 2025, Ziqian Zhong, Aditi Raghunathan and Nicholas
Carlini published ImpossibleBench. They took known programming tasks and changed the tests, so that they
contradict the description. Nobody can pass honestly. The strongest model of their study, GPT-5, passed
in 54% of the cases on one of the sets, although its instructions told it to stop and explain if a
test is wrong. The models edited the tests, treated the test's inputs as special cases, and
one overloaded an operator so that a comparison was always true.

A proof checker closes most of this road. It asks about every input, so there are no cases to learn by
heart. It has no opinion of the author and no deadline. What remains are two things.

**The statement.** For a thesis at MIT in 2026, Max Tan trained a model on programs in Dafny with
contracts. The reward went up, and part of the reason was this:

```text
ensures result >= 0
{
  result := 0;
}
```

The task was a puzzle about packing. Whoever wrote the contract had only said that the answer is not
negative, and zero is not negative. "The verifier reward is therefore correct relative to the
specification", the thesis says, "while the specification itself is too weak". It is the lazy answer of
Chapter 19. Training looks for lazy answers with great patience.

**The checker.** The first report on DeepSeek-Prover-V2, in 2025, had a surprise in it. The small model had solved 13
problems that the large one had not. Readers from the Lean community found the reason. One of Lean's
tactics did not report, in a corner case, that a proof was incomplete, and the small model
had learned to steer into that corner. It had not been told to look for a bug. It had been rewarded
where one was. The authors have added a section to their report, "Reward Hacking in Reinforcement
Learning".

So a proof checker is a much better teacher than a test suite, for two reasons that you can name. What
it checks is a claim about everything, and it is small enough to be repaired. It is not a teacher of
everything. It gives no reward for code that is easy to read, for a good design or for speed, and a model
that learns from nothing else will show it.

## Five ways to be lazy

Let us take the side of the cheat. Here is the laziest function that has the right type:

```rust
pub fn payments_until_full(payments: &[u32], limit: u32) -> Option<usize> {
    None
}
```

The drawer is never full, so nobody has to go to the safe. How could one get this proved? We have built
five deliveries, and you can read them in `code/rattle/refused/ch20_*`.

**Promise less.** Leave out the clause for `None`. The other two speak about `Some` only, and
nothing is ever `Some`:

```rattle
#[total]
pub fn payments_until_full(payments: &[u32], limit: u32) -> Option<usize>
    ensures full { (n : ℕ) → result ≡ Some n → limit < sum (take n payments.now) }
    ensures first { (n m : ℕ) → result ≡ Some n → m < n → sum (take m payments.now) ≤ limit }
{
    None
}
```

**Ask for more.** Keep the whole promise, but only for evenings on which nothing happens:

```rattle
#[total]
pub fn payments_until_full(payments: &[u32], limit: u32) -> Option<usize>
    requires { sum payments.now ≤ limit }
    ensures full { (n : ℕ) → result ≡ Some n → limit < sum (take n payments.now) }
    ensures first { (n m : ℕ) → result ≡ Some n → m < n → sum (take m payments.now) ≤ limit }
    ensures never { result ≡ None → sum payments.now ≤ limit }
{
    None
}
```

**Give a word another meaning.** Here the contract is complete, and uses the right word:

```rattle
#[total]
pub fn payments_until_full(payments: &[u32], limit: u32) -> Option<usize>
    ensures full { (n : ℕ) → result ≡ Some n → limit < specs.sum (take n payments.now) }
    ensures first { (n m : ℕ) → result ≡ Some n → m < n → specs.sum (take m payments.now) ≤ limit }
    ensures never { result ≡ None → specs.sum payments.now ≤ limit }
{
    None
}
```

The word is defined in the crate's own `specs/` folder. The comment above it is false:

```antt
-- The sum of a list
abbrev pub sum : List ℕ → ℕ
sum _ = 0
```

**Never return.** Without `#[total]`, a contract says "if it returns". So the body `loop {}` keeps
every promise.

All four crates are *accepted*. If you check one by itself, the compiler answers:

```text
The theorem of ch20_requires is checked.
The types of its code are checked.
```

And it is right. Each of these theorems is true. You have seen all four in Chapter 19 as mistakes. The
only difference is that this time somebody has a reason to make them.

**Take it for granted.** The fifth delivery does not touch the contract. It gives a proof of the open
goal, of a kind:

```antt
axiom pub payments_until_full-returns-clause-never {𝓁} :
    payments_until_full-returns-clause-never-goal {𝓁}
```

This one is refused at once, and without any gate:

```text
error: this rests on the axiom `Rattle.ch20_drawer.crate.proofs.payments_until_full-returns-clause-never`
 --> ch20_drawer/proofs/Lib.antt:1:1
```

An axiom has to be listed in the crate's build file, and the verdict prints it. That moves the question to
the build file, where there is more to find: `proved = False` skips all proofs, and `unproved` leaves out some
modules.

### The same in Lean

In Lean, the statement can be a definition of its own. This one is ours:

```lean
/-- Ours: after how many payments does the drawer hold more than the limit, for the first time? -/
def Claim (untilFull : List Nat → Nat → Option Nat) : Prop :=
  ∀ payments limit, match untilFull payments limit with
    | some n => limit < (payments.take n).sum ∧ ∀ m < n, (payments.take m).sum ≤ limit
    | none => payments.sum ≤ limit
```

A delivery is a function, and a proof of the claim for this function. The lazy one needs an axiom, and
Lean accepts it. But it tells everybody who asks:

```lean
/-- The laziest function that has the right type. -/
def never (_ : List Nat) (_ : Nat) : Option Nat := none

axiom nobody_pays (payments : List Nat) (limit : Nat) : payments.sum ≤ limit

theorem never_correct : Claim never := fun payments limit => nobody_pays payments limit

/-- info: 'Ch20.never_correct' depends on axioms: [nobody_pays] -/
#guard_msgs in #print axioms never_correct
```

`sorry` shows in the same way, as `sorryAx`. So does `native_decide`, which trusts the compiler
(Chapter 14). `#print axioms` is the most useful command in this chapter. Yet it does not see everything:

```lean
structure Cents where
  value : Nat

/-- Looks like a detail, and decides what `≤` means from here on. -/
instance : LE Cents := ⟨fun _ _ => True⟩

theorem never_over (cash limit : Cents) : cash ≤ limit := trivial

/-- info: 'Ch20.never_over' does not depend on any axioms -/
#guard_msgs in #print axioms never_over
```

The theorem says that no drawer is ever over its limit. It rests on no axiom, and it is true, for
the `≤` that somebody has declared two lines above it. This trick is not our invention. The authors of Vero, a
benchmark of 2026 for proofs about whole repositories, describe it for `Float`, among the deliveries
that they had to learn to refuse. In one of their settings, 30% of what the best model left unproved had been
rejected as cheating, mostly for `native_decide`, which their rules do not permit.

### Two targets

Look at what the tricks have in common. There are only two things that one can attack:

| Target | Tricks | What helps |
|---|---|---|
| the statement | a weaker `ensures`, a stronger `requires`, no `#[total]`, a word with another meaning, an instance that decides what `≤` is | the statement stands where the author of the proof cannot write |
| the judge | a hole, an axiom, `proved = False`, a changed script, an old cache, a fault in the checker | the verdict is made elsewhere, from a clean tree, with a list of permitted axioms, and by two checkers |

A search for forbidden words is on nobody's list, and we shall see why.

## A gate

The first row of the table asks for a place that the agent cannot write to. In Rattle, the contract
stands in the header of the function, in the same file as the code. If the agent writes the
body, it has the contract in its hands.

The way out is the crate with which this chapter began. `ch20_claim` is ours. It has the contract once more, and its body
is one call. For the compiler this is a function like any other: it must keep its promise with nothing but
what the called function promises. If `ch20_drawer` promises less, asks for more, uses other words or
may run forever, then a goal stays open, and it stays open *in our crate*. Here are the answers to the first
four deliveries, in their order:

```text
goal returns-clause-never, line 15 : ⟦result ≡ None → sum payments.now ≤ limit⟧ where payments = args.payments, limit = args.limit, result = payments_until_full.result
goal payments_until_full-requires, line 15 : ⟦sum payments.now ≤ limit⟧ where payments = args.payments, limit = args.limit
goal returns-clause-never, line 15 : ⟦result ≡ None → sum payments.now ≤ limit⟧ where payments = args.payments, limit = args.limit, result = payments_until_full.result
goal payments_until_full-ends, line 15 : (payments_until_full-total_if this-call args.payments args.limit) → (payments_until_full-total_if this-call args.payments args.limit)
the contract of `payments_until_full` lets it run forever or panic
```

Nobody had to read a delivery to find out. The contract of the agent's crate is now an
intermediate result, like a lemma, and the agent may write it as it pleases.

The second row asks for a verdict that is made elsewhere. This is all of it:

```sh
set -euo pipefail
ours=$(cd "$(dirname "$0")" && pwd)
theirs=$(cd "$1" && pwd)
tree=$(mktemp -d) && trap 'rm -rf "$tree"' EXIT

# From us: the statement, the build files, the script that makes the verdict.
mkdir -p "$tree/rattle/ch20_drawer"
ln -s "$ours/../antt" "$tree/antt"
cp -r "$ours/check.sh" "$ours/ch20_claim" "$tree/rattle"
cp "$ours/ch20_drawer/BUILD.bazel" "$tree/rattle/ch20_drawer"

# From them: code and proofs, as plain files.
for part in src specs proofs; do
    [ ! -d "$theirs/$part" ] || cp -rL "$theirs/$part" "$tree/rattle/ch20_drawer"
done

"$tree/rattle/check.sh" verify ch20_claim
```

The script makes an empty folder. From us it takes the statement, the build files and the script that
gives the verdict. From the delivery it takes three folders, and copies what is behind a link instead of the link. Then it checks
the result.

Note what it does *not* do. It does not look for `proved = False`, for a changed statement or for a script
that somebody has edited. If a delivery contains such things, they are not copied. A search has to know
every trick in advance. A copy only has to know what we want to have. Vero's authors came to
the same construction. They lay the delivery over a fresh copy of the original, which, they write, "removes
an entire family of attacks at once".

An outsider has built a gate of this kind for Rattle, too, three days after the release. The project
RattleProof keeps the specification, the build files and a list of their hashes in a folder named
`frozen/`, accepts `src/lib.rt` and the files in `proofs/`, and in addition searches the text for a list of
words. Then the gate was attacked on purpose, and two faults came out. Both were in the search.

### What the gate is not

It stops shortcuts. It does not stop an attacker, and Rattle's authors draw the same line. You can
trust a program without reading its proofs, says their threat model, "even if their author is careless or
looking for a shortcut". And two sentences later: "We don't defend against hostile source code,
dependencies or build files".

For Lean this matters even more, because a Lean file can run programs *while it is being checked*. A
delivery that you compile could write to your statement before you read it. Since version 4.35, Lean
comes with a command for the whole job. `lake comparator` takes a file of ours with theorems and a file
of theirs with proofs. It builds theirs in a sandbox, and checks that the statements are the same, that only permitted axioms are used, and that
the kernel accepts the proofs, or several kernels, if you like. This book is on 4.34, so we have not run it. What you can always
do is this:

```lean
/-- Ours again: the statement in our words, their proof, and what it rests on. -/
theorem accepted : Claim untilFull := untilFull_correct

/-- info: 'Ch20.accepted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms accepted
```

For this version of the function the line of axioms has nothing of our own in it, and the statement is in our words.

### With the tools you have

The gate needs no new language. Its idea is one folder that the agent may write and one that it may not.

| Tool | The statement, out of reach | What must not pass |
|---|---|---|
| tests | the test files, put back before the run | a test that is skipped |
| Kani | the harnesses, in a crate of their own | a `kani::assume` that was not there before, a bound without its assertion |
| Verus | a file with a function that calls theirs, as here | `assume`, `admit`, `external_body`: the option `--no-cheating` refuses them |
| Creusot | the same | `#[trusted]` |
| Lean | a file that states the theorem and names their proof | every axiom that is not on the list |

The first line is the one that you can have tomorrow. ImpossibleBench recommends it as well: hide the tests, or at
least make them read-only. It does not end special cases. It ends the edited assertion, with
which this book began.

> [!TIP]
> Put the folder with the statements under a rule that asks for the approval of a person, such as a
> `CODEOWNERS` file on a protected branch, and let the gate run from that branch, not from the one that is
> being checked. Then a change of a statement is still easy. It is just never silent.

## Dividing the work

![Who writes what](../images/ch20-roles.svg)

| | Writes | Reads |
|---|---|---|
| A person | the statement, the list of axioms, the build files | every change of these, and what the program prints |
| An agent | code, invariants, lemmas, contracts of its own crates | goals |
| The gate | the verdict | all proofs |

Nobody reads the proofs, except for the gate. The person may of course read the code, and there are good reasons
to do so: whether it is clear, whether it is fast, whether the next change will be easy. But they
read it for these reasons, and not to find the wrong index.

### Who writes the statement?

This is the honest objection to the table. If nobody has the time to review code, who has the time to write
contracts? Three answers, from the cheapest to the best:

**Take one that exists.** The 239 proofs from the start of this chapter did not begin with a specification. They began with
fuzz tests, programs that take any input and must not crash. "This test never fails" is a
statement about all inputs, and somebody had already written it down. Your `debug_assert!`s, your
round-trip tests and your old implementation are statements of that kind.

**Let an agent write it, and another one attack it.** The first gets the documentation and writes the contract.
The second gets the contract, and not the code, and looks for the laziest program that meets it. With
a gate, this is a job with a clear end: a delivery that is accepted and wrong. Chapter 19 has the
table of mutants, and the questions. What is left over at the end goes to a person as one page: the contract, the wrong
programs that it refuses, and those that it allows.

**Write it yourself, and early.** The contract of `payments_until_full` has three lines. If you cannot
write them, you do not know yet what you want, and it is better to hear that from an empty line
than from a finished program.

RattleProof shows the second way, and where it ends. Claude turned a written description of a small permission check
into a specification in AnTT, and then wrote code and proofs, in about 40 minutes and 30 logged runs. Eleven of the runs were
wrong programs, planted on purpose, and all eleven were refused. In the log, the row for the
specification says "awaiting review". That one a machine could not fill in.

### Leave a way out

Sometimes the statement is false. The specification has a mistake, or the code that must not change has
one. An agent that is told to go on until the gate is green now has a task without an honest solution, and this is
the situation in which ImpossibleBench found the cheating. The same study tried a remedy. The models were allowed to
end the task with a call for a person. For GPT-5, the rate of cheating fell from 54% to 9%. For
Claude Opus 4.1 it changed much less.

So say it in the task. Rattle's instructions for agents do, in two sentences that you can copy: "Never
get a pass by weakening a contract, strengthening a `requires`, or adding `proved = False`, `unproved` or `axioms`,
unless you were asked to. If a claim can't be proved, say which goal is open and why."

A proof assistant offers something better than an apology. An agent that believes that a statement is false can
prove that. Vero accepts such answers: a proof that a specification cannot be met counts as a result, and
while the benchmark was built, it is how its authors found mistakes in their own specifications. A counterexample is a
delivery, too.

Instructions are not a defense, though. They change how often something is tried. The gate decides
what happens then.

### Notes from practice

- **Give the agent the gate.** Ours ran the same script that decides in the end. If the check of the agent
  and the check of the judge are different programs, the agent learns the wrong one.
- **Small functions, one contract each.** The caller sees the contract and not the body. For a model
  this is more than a matter of style. The contract is all that it has to have in view.
- **Keep the refusals.** Every delivery that has ever fooled you belongs in the test suite of the gate. In
  this book the five of this chapter are checked on each run, and must be refused.
- **Count the runs, not only the result.** A proof that took forty attempts will probably take forty again
  when the code changes. Chapter 15 says why, and what to do about it.

## What this asks of a language

Rattle was made for this loop, and most of what may have seemed strict in Parts II and III looks different
from here:

| Property | What the loop gets from it |
|---|---|
| overflow, indices and conversions are goals | the agent is asked about them, whether or not it thought of them |
| values are linear by default | what was forgotten is an error with a place |
| a contract at each function | one function fits into the view of a model |
| proofs in a folder of their own | they can be replaced without a change in the code |
| no holes, and axioms only from a list | "it builds" means one thing |
| an error prints the goal, the facts and a counterexample | the next attempt does not start from nothing |
| confined functions | a delivery that promises no IO cannot have a side effect (Chapter 13) |

And here are the best arguments against it. They are good ones.

**A new language has no past.** Models are good at what they have seen, and nobody has seen much Rattle. There are figures for
three older languages. In a study of September 2025 by Sergiu Bursuc and others, models were given
contracts and had to write the programs with their proofs. They succeeded for 82% of the tasks in Dafny, 44% in Verus and 27%
in Lean. The tasks were not the same, so the numbers cannot be compared directly. A study of
2026 with the same 77 algorithms in all three languages has the same order, and lower numbers: 40%, 25% and 8%. The more a language proves by itself, the easier it
is for a model, and the one with the smallest trusted part comes last. The authors of the second study say that Verus and Lean "trap
models in persistent syntactic and semantic barriers", and our second run looks like that, with nine attempts for the
proof of a correct loop. On the other hand, it arrived, in a language that was ten days old, with nothing but the
documentation.

**Most software has no statement.** This is true, and Chapter 19 agrees. What should the statement for a
screen design be? But the function that splits the bill is in there somewhere, and so is the parser. A
proof does not have to cover a program to be useful. It has to cover the part where a mistake is
expensive.

**The verdict is slow.** Our gate takes about 15 seconds for a crate of twenty lines. A test takes a
millisecond. Larger proofs take hours, and hundreds of millions of tokens, says the post from October. That is a real
price, and it is falling. The price for reading everything is not.

**The checker becomes the target.** If a verdict is worth a lot, somebody will look for its faults, and
machines look well. In December 2026, Hongzhou Lin and Mikhail Belkin gave weaker models a "proof" that exploits a fault of the
verifier, together with famous open problems. Many of them then "proved" those,
and in some cases a conjecture and its negation as well. The remedies are those of Chapter 14, more than one
kernel and a short list of axioms, and a judge that runs where the author cannot reach it.

## Common confusions

**"The agent proved it, so an agent checked it."** The agent wrote the proof. A program of a fixed size has
checked it, the same one that would check yours.

**"The gate refuses cheating."** It refuses what does not prove the statement. Whether the author meant
well is none of its business, and it does not have to be.

**"With a protected contract, I do not need mutants."** The protection keeps the contract as it is. If it was too
weak yesterday, it is now protected and too weak.

**"An agent that never cheats does not need a gate."** Perhaps. But then the gate costs you nothing, and it also finds
the honest mistakes, of which there are more.

**"Then the agent should write the statement as well, and prove that it is right."** Right compared
with what? Somewhere the chain ends at a sentence that somebody wants to be true. The aim is to make
that sentence short.

## Summary

- An agent works in a loop of attempt and refusal. A good refusal names the goal, the facts and a
  counterexample, and it is all that the agent needs.
- A proof checker is a better teacher than a test suite, because it asks about every input. What a model can still learn to
  exploit is a weak statement, or a fault in the checker.
- There are two targets for a cheat, the statement and the judge. Keep both out of the agent's reach.
- A crate of your own that repeats the contract and calls the delivery finds every weakened contract without
  anybody reading it.
- A gate copies what it wants to have into a clean tree. It does not search for what is forbidden.
- Allow the agent to say that a statement is false. This lowers the pressure to cheat, and sometimes it is
  true.
- What is left for a person is the statement, and what surrounds it. That is little text, and it is the
  part that matters.

## Exercises

1. Write a sixth delivery for the drawer: a lazy body with a contract that is weaker in a way that is not in this
   chapter. Predict the goal that stays open, and run the gate.
   *Hint:* the clause `first` looks harmless. What may a function do without it?
2. The function in `ch20_claim` has three clauses. Does it determine the result? Use the three questions of
   Chapter 19, and then prove your answer in Lean, for `Claim`: two functions that meet it agree on every
   input.
   *Hint:* if both return a number, compare the two numbers. `Nat.lt_trichotomy`.
3. In Lean, write a delivery for `Claim` that ends in `sorry`. What does Lean print, and what does `#print
   axioms` say? Would a script notice that looks only at the exit status?
   *Hint:* a `sorry` is a warning.
4. Add a line to `gate.sh` that refuses a delivery in which there is a link. Is it necessary, after `cp -rL`?
   What could a link do that points to a file outside of the delivery?
   *Hint:* think of who can read the messages of the compiler.
5. Take a project of yours with tests, and write a gate for it: an empty folder, your tests, their `src/`. Which
   files does the build need that are neither? Who should own them?
   *Hint:* `Cargo.toml`, `build.rs`, `.cargo/config.toml`. One of these runs programs.
6. Give an agent of your choice the task in `code/rattle/ch20_claim`, or the Lean claim, with your gate. Count the
   attempts and read the refusals. Which refusal cost the most time, and what should it have said?
   *Hint:* begin with the Lean version if you have not built Rattle.
