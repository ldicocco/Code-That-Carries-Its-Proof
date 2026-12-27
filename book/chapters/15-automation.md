<!-- verified: rattle 3237c14 -->
# Chapter 15 · Automation

In Chapter 1 a single word, `omega`, closed a goal about division that would have taken half a
page by hand. It is tempting to think of such a word as an oracle. It is nothing of the kind. It
is a program that searches for a proof and writes it down, and the kernel reads what it wrote. If
the search goes wrong, the kernel refuses, and nothing is lost but time.

That one fact decides how much cleverness a prover can afford. A search may guess. It may use
random numbers. It may be a language model. In Chapter 14 the dumbest search that we could think
of was as trustworthy as any other, since the checker does not care where a term came from.

But an oracle has one advantage over a program: you do not have to understand it. A program that
searches has strengths and blind spots. It says "no" in several ways that mean different things.
It succeeds today and fails next month, after a change that seems to have nothing to do with it.
Whoever works with a prover, or lets a machine work with one, has to know a little of what goes on
inside. This chapter opens the box. Appendix D is the list of the tactics, and here you learn what
makes them work.

**In this chapter you will learn:**

- what a tactic leaves behind, and how to look at it
- how rewriting, linear arithmetic and congruence closure work, and where each of them ends
- how `grind` combines them, and what it needs from you
- which proofs survive a change of the program, and why
- what is different when a solver says "yes" and gives no proof
- how to read a "no": refuted, missing something, or out of budget

## What a tactic leaves behind

Here is a small puzzle. Two coffees and three cakes cost at most 12 euros. Neither a coffee nor a
cake costs less than 3 euros. Can that be? You see at once that it cannot. How would you convince
somebody who is slow but careful? You would say: the two coffees cost at least 6, the three cakes
at least 9, that makes 15, and 15 is more than 12.

Look at this argument with a programmer's eye. It consists of three facts, and of three numbers
that say how often to use each: the budget once, the price of a coffee *twice*, the price of a
cake *three times*. Add everything up, and the unknown prices cancel out. What remains is $12 \geq
15$, and that is false.

### A checker for arithmetic

So the numbers 1, 2, 3 are a **certificate** in the sense of Chapter 1. Here is the program that
checks one:

```rust
/// Stands for `coefficients[0]·x + coefficients[1]·y + constant ≥ 0`.
#[derive(Clone, Copy)]
struct Fact {
    coefficients: [i32; 2],
    constant: i32,
}

/// Whether the facts, each taken `times` times, add up to "a negative number ≥ 0".
/// An `i128` has room for the sum of any slice of facts, so nothing wraps around.
fn is_contradiction(facts: &[Fact], times: &[u32]) -> bool {
    let sum = |part: &dyn Fn(&Fact) -> i32| -> i128 {
        facts
            .iter()
            .zip(times)
            .map(|(fact, &n)| i128::from(n) * i128::from(part(fact)))
            .sum()
    };
    (0..2).all(|i| sum(&|fact| fact.coefficients[i]) == 0)
        && sum(&|fact| fact.constant) < 0
}
```

All that it does is multiply and add, in numbers that cannot overflow. The search for the numbers is another matter, and ours is as
clumsy as the one of the last chapter. It tries everything up to a bound:

```rust
/// Tries all ways to take each of the facts at most `most` times.
fn search(facts: &[Fact], most: u32) -> Option<Vec<u32>> {
    let base = most + 1;
    let places = u32::try_from(facts.len()).ok()?;
    (0..base.pow(places))
        .map(|n| (0..places).map(|i| n / base.pow(i) % base).collect())
        .find(|times: &Vec<u32>| is_contradiction(facts, times))
}
```

```rust
// Two coffees and three cakes for at most 12 euros. Neither costs less than 3.
let coffee = [fact(-2, -3, 12), fact(1, 0, -3), fact(0, 1, -3)];
println!("coffee and cake: {:?}", search(&coffee, 9));
```

```text
coffee and cake: Some([1, 2, 3])
```

For three facts and a bound of 9 this is fine. For thirty facts it would not end in your lifetime,
and people have thought for almost two hundred years about how to do it well. The checker stays
the same. *Finding is hard, checking is easy.*

### What `omega` writes

Now to a real prover. The puzzle in AnTT:

```antt
pub coffee : (x y : ℕ) → 2 * x + 3 * y ≤ 12 → 3 ≤ x → 3 ≤ y → ⊥
coffee x y budget hx hy = omega
```

`antt nf FILE NAME` prints the finished term, and this is what `omega` has put in the place of its
own name:

```text
λ x y budget hx hy. clash (fork 2 y (leaf x) (leaf 0)) (le 1 (add (mul (num 2) (at 1)) (mul (num 3) (at 2))) (num 12) budget (le 2 (num 3) (at 1) hx (le 3 (num 3) (at 2) hy start))) (zero-le {n = 0})
```

Do not try to read all of it. Look for the hypotheses. There is `le 1 … budget`, then `le 2 … hx`,
then `le 3 … hy`, and it ends with `start`. The budget once, `hx` twice, `hy` three times. It is
our certificate, in the form of a proof term. (`at 1` and `at 2` stand for `x` and `y`, and
`fork … leaf` is the table that says so.) `clash` is a theorem that was proved once and for all:
if such a sum comes out false, the hypotheses contradict each other.

Lean's `omega` has the same task and goes about it in another way. It eliminates one unknown after
the other. Its term for the puzzle takes nearly fifty lines on the screen, in which you also find
`2`, `-1` and `[2, 3]`, the coefficients of the step that removes `x`. The kernel accepts both.
The two tactics share a name and an idea, and not a line of code.

### Where adding is not enough

Is it always so simple? The program has a second puzzle, about a number that is even and odd:

```rust
// An even number that is odd: 2x ≥ 2y + 1 and 2x ≤ 2y + 1.
let parity = [fact(2, -2, -1), fact(-2, 2, 1)];
println!("even and odd:    {:?}", search(&parity, 9));
```

```text
even and odd:    None
```

No multiples lead to a contradiction, however long you search. The reason is that there *are* such
numbers, for example $x = 1$ and $y = \frac{1}{2}$. The facts contradict each other only for whole
numbers, and adding up does not know what a whole number is. `omega` does. It has one more kind of
step: if $2(x - y) \geq 1$ and $x - y$ is whole, then $x - y \geq 1$. Dividing and rounding is
allowed. So this goal is no problem in either system:

```lean
theorem parity (x y : Nat) (h : 2 * x = 2 * y + 1) : False := by omega
```

You have now seen the insides of a **decision procedure**. For questions of a certain form it
always answers, with a proof or with a counterexample. The art of using it is to know the form.

## Four engines

Nearly all automation in Lean and AnTT is made of four parts.

### Rewriting

`rw` and `simp` use equations from left to right. `rw` does it once, and `simp` until nothing
changes any more:

```lean
theorem tidy (f : Nat → Nat) (n : Nat) : f (0 + (0 + n)) = f n := by
  simp only [Nat.zero_add]
```

This is the engine that you understand best, since you know it from compilers: a list of rules
that make a term simpler. It has the weakness of all rule systems. Nothing says that a set of
rules comes to an end, or that it ends in the same place whatever the order was. A library's rules
are chosen with care, so that each makes something smaller. Yours may not be:

```antt
settled : (f : ℕ → ℕ) → ((n : ℕ) → f n ≡ f (f n)) → (a : ℕ) → f a ≡ 3
settled f h a = simp h
```

```text
ch15_loop.antt:8:17: RewriteUndetermined: in `settled`: `simp`: `h` has rewritten a term to one that contains that same term, and then that copy too, 3 rounds in a row. `simp` stops here by a rule of thumb, without proof that `h` would be applied for ever. Take `h` out of the list; if the proof needs it, apply it by hand
```

The equation is not wrong. As a *rule* it is bad, because its right side contains its left side.
If you want to use it, use it the other way round, or once with `rw`.

### Linear arithmetic

`omega` works on numbers, with `+`, `-`, `≤`, `<`, `≡`, multiplication by a fixed number, and
division by a fixed number. "Linear" means that no unknown is multiplied by another one.

What happens with `guests * (total / guests)`? This is a product of two things that are not fixed.
`omega` does not give up. It treats such a term as a number of its own, whose origin it does not
know. In the language of the message below, it is an *atom*. Sometimes that is enough, and
sometimes the origin matters. Then somebody has to supply a fact that connects the atom with the
rest, for instance the law of division, `guests * (total / guests) + total % guests = total`.

Who that somebody is depends on the tool. Here are three goals in AnTT:

```antt
rounded_down : (total guests : ℕ) → 0 < guests → guests * (total / guests) ≤ total
rounded_down total guests some = omega

more_costs_more : (a b c : ℕ) → a ≤ b → a * c ≤ b * c
more_costs_more a b c h = grind

joined : (xs ys : List ℕ) → length (xs ++ ys) ≡ length ys + length xs
joined xs ys = omega length-append
```

and the same three in Lean, without Mathlib:

```lean
theorem rounded_down (total guests : Nat) : guests * (total / guests) ≤ total := by
  have := Nat.div_add_mod total guests
  omega

theorem more_costs_more (a b c : Nat) (h : a ≤ b) : a * c ≤ b * c :=
  Nat.mul_le_mul_right c h

theorem joined (xs ys : List Nat) : (xs ++ ys).length = ys.length + xs.length := by
  grind
```

| Goal | AnTT | Lean's core |
|---|---|---|
| a rounded division, multiplied back | `omega` knows it | `omega`, after a lemma |
| a product grows with its factor | `grind` compares factors | a lemma |
| the length of two lists joined | a lemma in the list | `grind` knows it |

Neither column is the better one. AnTT's arithmetic knows divisions by a variable, which are an
everyday thing in programs. Lean's `grind` knows the marked lemmas of the standard library, so it
has heard of `length` and `++`, while AnTT only uses what you list. You trade a longer list for a
proof that says what it rests on.

### Congruence closure

The third engine knows only one rule: equals may be replaced by equals. That sounds like
rewriting, and the difference is that it does not go in a direction. It puts all terms of a
problem into classes. Each given equation merges two classes. Whenever two calls have equal
arguments, their results are merged too, and this goes on until nothing changes.

![Merging two classes merges the calls that depend on them.](../images/ch15-congruence.svg)

```antt
pub same_cell : (f : ℕ → ℕ → ℕ) (a b c d : ℕ) → a ≡ b → c ≡ d → f a d ≡ f b c
same_cell f a b c d p q = cc
```

If you have written a compiler pass for common subexpressions, you have written half of it. It is
fast and always ends. And what does it write down? For a function with one argument, this goal

```antt
same_result : (f : ℕ → ℕ) (a b : ℕ) → a ≡ b → f a ≡ f b
same_result f a b h = cc
```

gets this proof:

```text
λ f a b h. λ i. f (h i)
```

You wrote the very same term in Chapter 6 and called it `along`. Walk along the path `h`, and
apply `f` to the point where you are.

### All at once: `grind`

Real goals mix all of this. The length of a list occurs in an inequality, which follows from an
equation that holds in one branch of an `if`. None of the three engines can do that alone. `grind`
lets them work on one board. Everything that is known is written there: classes of equal terms,
inequalities, open cases. Each engine reads what the others have added, and adds something itself.
If arithmetic finds that `n ≤ m` and `m ≤ n`, it tells the classes that `n` and `m` are equal, and
that may make two calls equal, and so on. When nothing new can be found, `grind` splits into cases
and goes on in each.

It works by contradiction. The negation of the goal goes on the board with the rest, and `grind`
wins if the board becomes impossible.

There is one thing that it needs from you: **lemmas**. A lemma such as `sum_append` holds for all
lists, and the board can only hold facts about particular terms. So `grind` looks for terms on the
board that fit the lemma's left side, `sum (… ++ …)`, and adds the lemma for these. Lean's `grind`
takes the lemmas that a library has marked, and those that you name. AnTT's takes those that you
name.

What `grind` does *not* do is just as important. It does no induction. It invents no lemma. A
theorem about a recursive function needs a proof by recursion, and there is a step in it that
somebody has to think of. This is where people and language models earn their money.

### A chain of forty steps

A last example, to have it said that none of this is intelligence:

```antt
chain : (P : ℕ → Type 0) → ((n : ℕ) → P (n + 1) → P n) → P 40 → P 0
chain P h p = search depth 41
```

A child sees that one can go down from 40 to 0. `search` applies `h` forty times, and it has to be
told that it may go that deep. The better proof is a function by recursion on the number, three
lines long, and it works for *every* start (Exercise 4). Automation replaces patience. It does not
replace the idea.

## What survives a change

Programs change, and their proofs have to follow. For anybody who maintains a verified program,
this is a bigger part of the work than the first proof. So let us make an experiment.

In Chapter 1 the first guests pay the extra cent. Suppose that the owner of the restaurant prefers
that the *last* ones do. We swap the two halves of the list:

```lean
def split (total guests : Nat) : List Nat :=
  List.replicate (guests - total % guests) (total / guests)
    ++ List.replicate (total % guests) (total / guests + 1)
```

The specification does not change by a letter. A split of 1000 cents among three is now 333, 333,
334, and it is as fair as before. What about the proof? We take the one of Chapter 1 as it stands
and run it on the new function:

```lean
/--
error: invalid 'calc' step, left-hand side is
  total % guests * (total / guests + 1) + (guests - total % guests) * (total / guests) : Nat
but is expected to be
  (guests - total % guests) * (total / guests) + total % guests * (total / guests + 1) : Nat
-/
#guard_msgs in
example (total guests : Nat) (some_guest : 0 < guests) :
    Ch01.Fair total guests (split total guests) := by
  have extra_lt : total % guests < guests := Nat.mod_lt total some_guest
  constructor
  · simp only [split, List.length_append, List.length_replicate]
    omega
  · have back : guests * (total / guests) + total % guests = total :=
      Nat.div_add_mod total guests
    have all : total % guests + (guests - total % guests) = guests := by omega
    simp only [split, List.sum_append, List.sum_replicate_nat]
    calc total % guests * (total / guests + 1)
            + (guests - total % guests) * (total / guests)
        = (total % guests + (guests - total % guests)) * (total / guests)
            + total % guests := by simp only [Nat.mul_add, Nat.add_mul]; omega
      _ = total := by rw [all, back]
  · intro a ha b hb
    simp only [split, List.mem_append, List.mem_replicate] at ha hb
    omega
```

Two of the three parts go through: the number of shares, and that they are close to each other.
Both let `omega` do the work, after the definition was unfolded. The part about the sum is
refused. It contains a calculation by hand, and its first line is a formula with the terms in the
old order.

Note *where* the error appears. `simp only [split, …]` ran without complaint and produced a
different goal from the one that the author saw. The command after it stumbles. In a long script
the distance between cause and message can be large, and you have to replay the script step by
step to find it.

Now a version that states the facts and leaves the rest to `grind`:

```lean
theorem split_fair (total guests : Nat) (some_guest : 0 < guests) :
    Ch01.Fair total guests (split total guests) := by
  have extra_lt := Nat.mod_lt total some_guest
  have back := Nat.div_add_mod total guests
  have all : guests - total % guests + total % guests = guests := by omega
  constructor
  · grind [split]
  · grind [split, List.sum_replicate_nat]
  · grind [split]
```

This proof accepts the old function as well as the new one. We have not said in which order things
are added, and so nobody can be wrong about it.

In AnTT the experiment has the same result. The chain of equations by hand (Chapter 16 shows it)
is refused, because its first link names the two lists in the old order. The version with `grind`
passes without a change:

```antt
split_sum : (total guests : ℕ) → 0 < guests → sum (split total guests) ≡ total
unfolding split
split_sum total guests some =
  grind (sum_append, sum_replicate, mod-lt total some, div-add-mod total guests)
```

The lesson is not that proofs by hand are bad. It is that **a proof breaks where it says more than
it needs**. A calculation says in detail how the formula looks. A list of facts says what matters:
how sums behave, and how division behaves.

### Scripts and terms

The experiment also shows a difference in style. A Lean proof is often a **script**, a list of
commands, each of which changes a state that you see only by running it. AnTT has no scripts, by
design. A tactic there is an expression that stands where a term is wanted. A proof keeps the
shape of the thing that it proves, with small holes that a search has filled.

Scripts are quicker to write by trial and error, since after each command you look at what is
left. Terms are easier to read cold, and an error is reported at the place that is wrong. Lean
allows both, and people mix them. Which of the two suits a language model better is an open
question with good arguments on both sides. A model likes to see the state after each step, as a
script gives it. It also has a limited memory, for which a term with its context in plain sight is
better. Chapter 20 returns to this.

## An answer without a proof

There is another family of tools. Verus, Dafny and many others translate the program and its
contract into one large formula and hand it to an **SMT solver**, usually Z3. The question is "can
this go wrong?", and if the answer is `unsat`, "no assignment makes it go wrong", then the program
counts as verified.

Inside such a solver you find the engines of this chapter: congruence closure, linear arithmetic,
instances of lemmas, cases. `grind` was made after its model. But the solver's inner loop has been
tuned for decades, and it need not write down a proof term. That makes it fast, and with it whole
functions are proved without a word from the author. The price has two parts.

**The answer has to be believed.** There is no term, so there is no kernel. If the solver has a
bug, or the translation into a formula has one, a wrong program is verified and nobody notices.
This does happen. AnTT's overview counts at least 97 reports that the Verus project itself has
labeled as soundness problems, in the tool or in its library, and adds fairly that a long list
also shows years of scrutiny. The trusted part is more than a hundred thousand lines, by the same
count, and not some thousands (Appendix F).

**The answer may change.** A solver makes thousands of arbitrary choices, such as which case to
look at first. They may depend on the order of the formulas and even on names. In 2023 a group at
Carnegie Mellon measured how much this matters. They took 17,043 queries from six verified
projects and changed each in ways that mean nothing: they reordered the assumptions, renamed the
symbols, or gave the solver another random seed. With the newest version of Z3 at the time, 2.6%
of the queries were *unstable*, which means that some of the variants could no longer be proved
reliably. In the worst project it was 5%.

They also looked for the cause. Between two versions of Z3, 285 queries had become unstable. For
115 of them the culprit was a single change to the solver, of eight added lines and two deleted
ones, which altered the order in which it sorts the parts of an "or". Nothing had become wrong by
it. The paper calls its tool *Mariposa*, the Spanish word for butterfly.

For a team this means that a proof can fail in a function that nobody has touched. The guides of
Verus and Dafny have advice for this, and you will recognize it. Between them they say: split
large proofs into small lemmas, keep definitions shut until they are needed, avoid statements
about "all", and measure how much a proof varies.

> [!NOTE]
> Statements about "all" are the delicate point. The solver has to choose for which terms it uses
> `forall x. P(f(x))`. It waits for a term of a certain shape, here `f(…)`, and this shape is
> called a **trigger**. If the trigger is too narrow, the solver does not find the fact that it
> needs. If it is too wide, one instance produces the next one, forever.

### Is a prover with a kernel immune?

Against wrong answers, yes. Against unstable ones, no. `grind` makes choices too, and a new
version of Lean may make them differently. AnTT's own list of faults counts 148 cases in which "a
tactic's choice moved with spelling, order, the cache or an option". A proof that was found
yesterday is no promise that it will be found tomorrow.

There is a remedy that the other family does not have. *The result can be kept.* In Lean, `simp?`
and `grind?` tell you which lemmas were used, and you can write down exactly these. In the extreme
case you keep the term itself. Then no search takes place when the project is built, only a check,
and a check does not depend on luck.

### A solver with a certificate

The two families can be joined. If a solver writes down *something* from which its answer can be
checked, the solver itself need not be trusted. For the simplest kind of solver, for formulas with
`and`, `or` and `not`, this has become normal. Lean's `bv_decide` uses it. It turns a goal about
machine words into such a formula, runs an external solver, and gets a certificate back:

```lean
theorem no_carry (x y : BitVec 32) (h : x &&& y = 0) : x + y = x ||| y := by
  bv_decide

/-- info: 'Ch15.no_carry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 no_carry._native.bv_decide.ax_1_5] -/
#guard_msgs (whitespace := lax) in #print axioms no_carry
```

If two words have no bit in common, adding them is the same as `or`. For 32 bits there are
$2^{64}$ cases, and the proof takes a moment. The certificate is read by a checker that was
written in Lean and proved correct there. Look at the last axiom in the list, though. The checker
is run as a compiled program, for speed, and the axiom says "it returned yes". So the compiler is
trusted here, and Lean does not hide it. This is the bargain of Chapter 14 again, and a much
better one than believing a solver.

## Three kinds of no

A tactic that fails tells you something, and most beginners do not read it. There are three cases.

### No, it is false

```antt
smaller : (a b : ℕ) → a ≤ b → a < b
smaller a b h = omega
```

```text
ch15_refuted.antt:7:17: TacticRefused: in `smaller`: `omega`: the goal does not follow from what it read. All of that holds, and the goal fails, at `a` = 0, `b` = 0. It read 1 hypothesis about numbers. A fact that it needs may stand in no hypothesis: hand it over in the list, `omega h`
  `grind` with the same list may prove it: it also splits on the premise of a hypothesis, opens more records and compares products by their factors
```

`omega` gives values, `a = 0` and `b = 0`. Put them into the statement: $0 \leq 0$ holds, and $0 <
0$ does not. The goal is false, and no effort will prove it. The statement has to change, or a
hypothesis is missing. This is the most valuable message that a prover can give, and it is worth
asking for: *before you try to prove something, let the machine try to refute it.*

### No, something is missing

```antt
more_costs_more : (a b c : ℕ) → a ≤ b → a * c ≤ b * c
more_costs_more a b c h = omega
```

```text
ch15_maybe.antt:7:27: TacticRefused: in `more_costs_more`: `omega`: the goal does not follow from what it read. All of that holds, and the goal fails, at `a` = 0, `c` = 0, `a * c` = 1, `b` = 0, `b * c` = 0. These values may be no real counterexample: `omega` takes `a * c` for a number of its own, and may not know how it depends on `a`. It read 1 hypothesis about numbers. A fact that it needs may stand in no hypothesis: hand it over in the list, `omega h`
  `grind` with the same list may prove it: it also splits on the premise of a hypothesis, opens more records and compares products by their factors
```

Values again, and here they are nonsense: `c` is 0, `a` is 0, and `a * c` is 1. `omega` took the
product for an atom and gave it any value that it liked. The message even warns you. So the goal
has not been refuted. What the values tell you is *which fact the tactic does not know*. "If `a`
is 0, then `a * c` is 0" is one of the facts that would have excluded them.

So this is the first thing to do with a counterexample: **check whether it is possible**. If it
is, your claim is wrong. If it is absurd, it names the lemma that is missing.

### No, I have stopped looking

```antt
chain : (P : ℕ → Type 0) → ((n : ℕ) → P (n + 1) → P n) → P 40 → P 0
chain P h p = search
```

```text
ch15_depth.antt:7:15: NoProofFound: in `chain`: `search`: no proof of `P 0` was found. It stopped 5 lemmas deep, with lemmas still to try (`depth n` at the end of the call sets that bound). These fit the goal, but a premise of each was left unproved: `h`
  what is tried: the hypotheses, which are the variables that can be written where the call stands, applied backward; their fields; then congruence closure. antt's docs/primer-tactics.md has the order and the bounds, under `search L`. No lemma is tried, because this `search` has no list: give it the lemmas that it may apply, `search (lemma₁, lemma₂)`, or apply one by hand
```

"It stopped 5 lemmas deep, with lemmas still to try." This says nothing about the goal. The same
holds when a step limit is reached, or in Lean when it reports "maximum recursion depth" or a
number of heartbeats. You can raise the limit. Often it is better to make the step smaller: state
a fact on the way, prove it by itself, and go on from there.

| The tactic says | It means | Do this |
|---|---|---|
| values, and they are possible | the goal is false | change the statement or add a hypothesis |
| values, and they are absurd | a fact is missing | find the lemma that excludes them |
| stopped, limit reached | nothing | a smaller step, then a higher limit |

This table matters even more if a language model does the work. A program that treats every "no"
alike will try the same thing in ten variations. One that reads the values knows whether to repair
the proof, the program or the claim.

## Putting it together: three attempts at a sum

Let us watch a real session. We want to prove that the shares of Chapter 1's splitter add up to
the total. A first attempt, with no lemma at all:

```antt
first_try : (total guests : ℕ) → sum (split total guests) ≡ total
unfolding split
first_try total guests = grind
```

```text
ch15_session.antt:11:26: NoProofFound: in `first_try`: list a lemma about the terms that it did not look into — `grind` found no proof.
  It did not look into `sum`, `split total guests`, `replicate {0}`, so these may not break the goal: the goal fails, where it asks for `sum (split total guests) ≡ total`, at `sum (split total guests)` = `1`, `guests` = `1`, `guests - total % guests` = `1`, `total` = `0`, `total % guests` = `0`, `guests * (total / guests)` = `0`
```

Is the counterexample possible? One guest, a total of 0, and `sum (split total guests)` is 1. We
know better: a list with one zero in it has the sum 0. So a fact is missing, and the first line
says where: it did not look into `sum`. The splitter joins two lists, and we have a lemma about
the sum of two lists joined:

```antt
second_try : (total guests : ℕ) → sum (split total guests) ≡ total
unfolding split
second_try total guests = grind sum_append
```

```text
ch15_session.antt:17:27: NoProofFound: in `second_try`: list a lemma about the terms that it did not look into — `grind` found no proof.
  It did not look into `sum`, `replicate {0}`, so these may not break the goal: the goal fails, where it asks for `sum (split total guests) ≡ total`, at `sum (split total guests)` = `1`, `guests` = `1`, `guests - total % guests` = `1`, `total` = `0`, `total % guests` = `0`, `sum (replicate (total % guests) (total / guests + 1))` = `1`, `guests * (total / guests)` = `0`,
    `sum (replicate (guests - total % guests) (total / guests))` = `0`
```

Now it has got further. The sum has been taken apart, and the values show both halves. Look at the
first one: `total % guests` is 0, so `replicate (total % guests) …` is a list with *no* elements,
and its sum is supposed to be 1. That is absurd, and it names the lemma that is missing, the one
about the sum of a repeated value:

```antt
third_try : (total guests : ℕ) → sum (Ch16.split total guests) ≡ total
unfolding Ch16.split
third_try total guests = grind (sum_append, sum_replicate)
```

This is accepted. (`Ch16.split` is the same splitter under its full name, since this chapter's file
has a second one.) Two lemmas, both found by reading what the machine had written. The arithmetic
with quotient and remainder, half a page in Chapter 1's version, is not even mentioned.

And there is a surprise. Look at the statement. In Chapter 16 the theorem has the hypothesis
`0 < guests`, and here it is gone. `grind` did not need it. With no guests the splitter returns
`total` shares of one cent each, as Chapter 1 noticed. That is not a sensible split, and its sum
is right. Automation is a cheap way to find out which of your assumptions you really need.

## Common confusions

**"A proof by `omega` is less certain than one by hand."** Both end as a term, and the same kernel
reads them. What differs is how much you learn from reading them.

**"If `grind` cannot do it, it is false."** You have seen three kinds of no. Only possible values
refute.

**"More lemmas in the list are always better."** Each lemma adds facts to the board, and facts
make more facts. A long list can turn a proof that takes a moment into one that hits a limit. Add
a lemma for a reason.

**"SMT solvers are unsound."** That is not the point, and no more true of them than of other large
programs. The point is that you have no way to check a single answer, and that a proof may stop
working after a harmless change.

**"With good automation I do not need to think of invariants."** No tactic in this chapter does
induction or invents a statement. What is true in the middle of a loop has to come from somebody
(Chapter 11).

**"Automation makes proofs unreadable."** It can. A proof that names three facts and says `grind`
may tell a reader more than thirty lines of rewriting.

## Summary

- A tactic is a program that writes a proof. The kernel reads the result, so a tactic may guess.
- A contradiction between linear inequalities has a short certificate: how often to use each of
  them. Whole numbers need rounding in addition.
- Rewriting uses equations in one direction, congruence closure uses them in both, and `omega`
  does linear arithmetic. `grind` lets them work together and needs lemmas from you.
- No tactic here does induction or finds a lemma that was not there.
- A proof breaks where it says more than it needs. Facts plus a search survive changes that break
  a calculation.
- An SMT solver is faster and gives no proof. You have to believe it, and its answers can change
  for no visible reason.
- A counterexample that is possible refutes the goal. One that is absurd names the missing lemma.
  A limit that was reached says nothing.

## Exercises

1. The facts are $x + y \leq 10$, $x \geq 6$ and $2y \geq 9$. Find the three multipliers by hand,
   and check them with `is_contradiction`. Then prove the same in AnTT and look for your numbers
   in the term.
   *Hint:* get rid of `x` first. How often do you need the second fact if you take the first one
   twice?
2. Prove by hand that $2x = 2y + 1$ has no solution in whole numbers. Which step of your proof is
   not "adding up multiples of the facts"?
   *Hint:* divide by 2, and say why the result may be rounded.
3. Prove `total ≤ guests * (total / guests + 1)` for `0 < guests` in both systems. Compare what
   you have to supply.
   *Hint:* in Lean, `Nat.div_add_mod`, `Nat.mod_lt` and `Nat.mul_add`. In AnTT, try the obvious
   word first.
4. Prove the chain of forty steps for every start `n` instead of 40, in Lean or in AnTT, without a
   search.
   *Hint:* recursion on `n`. In AnTT, `n + 1` and `suc n` are equal by `omega`, and `subst P`
   carries the evidence over.
5. Change the splitter so that the first guest pays the whole remainder. That one pays
   `total / guests + total % guests`, and the others `total / guests`. Which parts of `Fair` can
   still be proved? What does the prover say about the other one?
   *Hint:* four guests and a total of 3. Is the counterexample possible?
6. Take a proof of yours that ends in `grind` or `simp`, in any project. Ask `grind?` or `simp?`
   what it used, and write that down in its place. Would you want every proof in a project to look
   like this?
   *Hint:* think of the change in this chapter's experiment, and of a new version of the prover.
   The two pull in different directions.
