<!-- verified: rattle 3237c14 -->
# Chapter 11 · Loops, Measures and Termination

Read a loop that you did not write, and try to say what it does. You will probably run it in your
head for two or three turns and then guess the pattern. The guess is usually right. It is also the
moment at which many reviews go wrong, since the interesting turns are the first one, the last
one, and the one where two counters meet.

A proof has no access to "and so on". It cannot run the loop, because it does not know how many
turns there will be. All that it can do is what induction does: say what is true before every
turn, show that one turn keeps it true, and see what it means when the loop stops.

The sentence that is true before every turn is called the loop's **invariant**. The compiler can
work out nearly everything else about a function on its own. This sentence it needs from you, or
from the machine that wrote the loop. A second thing that it needs is a reason why the loop stops
at all.

**In this chapter you will learn:**

- what an invariant is, and why it is an induction hypothesis under another name
- a way to find one, starting from the postcondition
- the questions that a loop has to answer, and how to tell from a failed goal which one went wrong
- what a measure is, and why it is a natural number
- how functions that call themselves are treated, and what to do if nobody knows whether a loop
  ends
- what the same loop looks like in Lean, as recursion and as a loop

## The sentence that stays true

The till gives change. For an amount in cents it wants to know how many two-euro coins to take,
and what is left. A processor could divide. We take the coins away one at a time:

```rattle
#[total]
pub fn coins(cents: u32) -> (u32, u32)
    ensures all { result.0 * 200 + result.1 ≡ cents }
    ensures rest { result.1 < 200 }
{
    let mut coins = 0;
    let mut left = cents;
    while left >= 200 {
        left -= 200;
        coins += 1;
    }
    (coins, left)
}
```

Here are the variables for 730 cents, each time the program arrives at the word `while`:

| arrival | `coins` | `left` | `coins * 200 + left` |
|---|---|---|---|
| first | 0 | 730 | 730 |
| second | 1 | 530 | 730 |
| third | 2 | 330 | 730 |
| fourth | 3 | 130 | 730 |

Two columns change. The last one does not, and this is no coincidence. A turn takes 200 cents out
of `left` and puts one coin on the other side. Money moves, and none of it appears or disappears.
So we have found a sentence that is true at every arrival:

> the value of the coins, together with what is left, is the amount that we started with.

Look at what this sentence gives us at the fourth arrival. The test `left >= 200` fails, so `left`
is below 200, which is the clause `rest`. The sentence itself is the clause `all`. The function is
correct, and we did not count the turns.

### One turn is enough

![The four questions of a loop](../images/ch11-turn.svg)

The argument has four parts, and only the second is about the body of the loop:

1. **Start.** The sentence is true when the loop is reached for the first time.
2. **Step.** If it is true, and the test succeeds, then it is true again after one turn.
3. **End.** If it is true, and the test fails, then what we wanted holds.
4. **Progress.** Something gets smaller in each turn and cannot do so forever.

You know the first three from Chapter 3. They are a proof by induction over the number of turns.
The start is the base case. The step is the inductive case, and the invariant is its hypothesis.
What is different is who chooses the hypothesis. In a proof about lists, the theorem often is the
hypothesis, and one gets it for free. For a loop somebody has to say it.

The step deserves a second look, since it is where people get confused. It does not say that the
sentence is true. It says that *if* it is true before a turn, it is true after it. The turn may
start from any state that the sentence allows, also from one that the program never reaches. This
will explain an error message soon.

## Finding it

There is a method that works surprisingly often. Start at the end. After the loop we want:

```text
result.0 * 200 + result.1 ≡ cents       result.1 < 200
```

The second half is false during the loop. It is just the test, turned around, so the loop itself
takes care of it. The first half stays. Put the variables in the place of the result, and you have
the invariant.

A second pattern is as frequent. A loop over a list wants this in the end:

```text
total ≡ sum prices
```

During the loop, this is false, because some prices have not been added yet. So give the missing
part a name, and say what is true instead:

```text
total + (the sum of the prices that are still to come) ≡ sum prices
```

When nothing is to come any more, the sentence turns into the one that you wanted. *Take the
postcondition, and replace a constant by something that arrives at it.* "Nothing" was the
constant, and "what is still to come" arrives at it.

You can also phrase it for what has been done: `total` is the sum of the prices up to `i`. The two
are equivalent. The version with the rest is often easier to prove, because a list is taken apart
from the front, and the next price is the first of the rest.

### Four ways to be wrong

A wrong invariant is refused, and *which* goal is refused tells you what is wrong with it. We take
the same function four times, each time with one mistake in what we say about it:

| what we claim | the goal that fails | a state that shows it |
|---|---|---|
| `coins * 200 + left ≤ cents` | `returns-clause-all` | 1 cent, 0 coins, 0 left |
| `coins + left ≡ cents` | `loop-left-preserved` | 200 cents, 0 coins, 200 left |
| the right one, and `0 < coins` | `loop-left-init` | 0 cents |
| the right one, with the measure `coins` | `loop-left-smaller` | 0 coins, 200 left |

The states in the last column are the compiler's own. If its tactic can, it answers with numbers
for which the goal is false. This is what it says about the first line:

```text
goal returns-clause-all, line 14 : ⟦result.0 * 200 + result.1 ≡ cents⟧ where cents = args.cents, result = (loop-left.coins, loop-left.left)
-- at `known.args.cents` = `1`, `known.loop-left.coins` = `0`, `known.loop-left.left` = `0`
```

**Too weak at the end.** The first sentence is true at every arrival. It is just not enough. One
cent, no coins and nothing left: the program never gets there, as you can see. But the sentence
allows this state, and *after a loop, nothing is known except its invariant and that the test has
failed*. If a counterexample looks impossible to you, ask why it is impossible. The answer is the
part that is missing in the invariant.

**Not kept by a turn.** The second sentence forgets that a coin is worth 200 cents. It is true at
the start, and after one turn it is not.

**False at the start.** The third one holds after the first turn. An invariant must also be true
when nothing has happened yet, and for an amount of 0 cents nothing ever happens.

**Nothing gets smaller.** The fourth is about the measure, to which we come below.

When several goals fail, begin with the loop. In the second function the contract fails as well,
but only because the invariant is wrong. A list of ten open goals after a small change is
typically one sentence that needs repair.

### Nobody has to trust it

What happens if an invariant is wrong and nobody notices? Nothing, because this cannot happen. An
invariant is not an assumption. It is a proposal, and the four questions check it. A bad one makes
a proof fail, and no invariant, however strange, makes a wrong program pass.

For code that is written by a machine this is good news. The contract is what you have to read
(Chapter 19). Invariants you may leave to whoever has the patience. How good are language models
at them? A study from November 2025 gave 210 problems to three of them. The best, GPT-4o, found an
invariant for 78 percent. When it had to repair one that was wrong, it succeeded in 16 percent
(Akhond and others, a preprint, Appendix I). That model was old even then, so take the numbers as
history. The distance between them is what is worth remembering. To write an invariant is to guess
a pattern. To repair one is to read an error message about a state that never occurs, and to see
what it means. You now know how to read it.

## Writing it down for Rattle

In Rattle, invariants stand in a file of their own, `proofs/Invariants.antt`. For our coins it
says:

```antt
abbrev pub coins {𝓁} : coins-given {𝓁, _}
coins = record {
  loop-left = λ now. now.coins * 200 + now.left ≡ now.cents;
  loop-left-measure = λ now. now.left;
}
```

There is one record for each function and two fields for each loop. The name of a loop is made
from the first variable in its test, so this one is `loop-left`. `now` is the state at the moment
at which the program arrives at `while`: a record with every variable in scope. The second field
is the measure.

You do not have to remember the names. Leave the file away, and the compiler prints the record
that it wants, here for a loop over a variable `n`:

```text
abbrev pub collatz {𝓁} : collatz-given {𝓁, _}
collatz = record { loop-n = ..; loop-n-measure = ..; }
```

Now the sum of a list, with the invariant from above:

```rattle
#[total]
pub fn total(prices: &[u32]) -> u32
    requires { sum prices.now < 2 ^ 32 }
    ensures { result ≡ sum prices.now }
{
    let mut total = 0;
    let mut i = 0;
    while i < prices.len() {
        total += prices[i];
        i += 1;
    }
    total
}
```

```antt
abbrev pub total {𝓁} : total-given {𝓁, _}
total = record {
  loop-i = λ now. now.total + sum (drop now.i now.prices.now) ≡ sum now.prices.now;
  loop-i-measure = λ now. length now.prices - now.i;
}
```

`drop now.i …` is the list without its first `i` elements, so it is what is still to come. The
slice is a reference, and as in a contract we write `now.prices.now` for what it points to. (In
the measure the compiler has done that already, and there it is just `now.prices`.)

The invariant answers a question that we did not ask. `total += prices[i]` could overflow, and
there is a goal about this. The total, plus this price, plus the rest is `sum prices`, which is
below $2^{32}$ by the contract. So one sentence serves the bound and the result. This is common.
An invariant that says exactly what is in the variables tends to be enough for all the small
questions too.

What is left is a fact about lists that has nothing to do with loops. What is to come at place `i`
is the price there, followed by what is to come at `i + 1`:

```antt
pub sum_nil : sum [] ≡ 0
unfolding sum
sum_nil = refl

pub sum_cons : (price : ℕ) (rest : List ℕ) → sum (price ∷ rest) ≡ price + sum rest
unfolding sum
sum_cons _ _ = refl

-- What is left at place `i` is the price there, and what is left after it.
pub sum_drop : (prices : List ℕ) (i price : ℕ)
    → get_elem? prices i ≡ some price
    → sum (drop i prices) ≡ price + sum (drop (i + 1) prices)
unfolding sum
sum_drop prices i price found = ap sum (drop_next prices i found)
```

With these lemmas in its set of rules, the tactic does the rest. This is the usual division of
labor: the invariant is the idea, a lemma or two connect it to the data, and arithmetic is left to
the machine.

### A loop over a list

Nobody writes that loop with an index if the language has `for`:

```rattle
#[total]
pub fn total_for(prices: &[u32]) -> u32
    requires { sum prices.now < 2 ^ 32 }
    ensures { result ≡ sum prices.now }
{
    let mut total = 0;
    for &price in prices {
        total += price;
    }
    total
}
```

```antt
abbrev pub total_for {𝓁} : total_for-given {𝓁, _}
total_for = record {
  loop-price = λ now. now.total + sum now.price-iterator ≡ sum now.prices.now;
}
```

`now.price-iterator` is what the iterator has not handed out yet, as a list. The invariant is the
sentence that we had in English, word for word, and `drop` and `i` have disappeared. So has the
measure. An iterator over a slice gets shorter with every element, and the library has proved this
once for everybody. The two goals about the index, that it is inside the slice and that `i + 1`
does not overflow, are gone together with the index. A `for` is not only shorter to write. It also
asks less.

### What a loop forgets

When the compiler comes to a loop, it forgets what it knew about the variables that the loop
changes. It has to, as it does not know which turn it is in. It keeps what it knows about all
others. The sorted list that you were given is still sorted inside the loop, and you do not have
to repeat that.

Sometimes a variable changes and you need its old value. A parameter that the loop overwrites has
the name `now.args.a` for its value at the call. We will use this in a moment.

With two loops, one inside the other, this rule is the usual trap. The inner loop also forgets.
Whatever the outer loop needs to know about a variable that the inner one changes has to be said
in the invariant of the inner loop too.

### Why not next to the loop?

Verus and Dafny put the invariant in the source, between the test and the body (Chapter 17). There
it has a good place. Whoever reads the loop sees at once what it is about, and whoever changes the
loop sees what else has to change.

Rattle's argument for the other place is about readers. In its projects, `specs/` and the clauses
in the source are what a person has to read. `proofs/` is what only the compiler has to read. An
invariant is a step of a proof, so it belongs to the second group, and it may be long and ugly
without being in anybody's way. For code that people maintain by hand, the first arrangement seems
better to us. For code that is replaced as a whole when it changes, the second one is consistent.
In both cases a good invariant is worth a comment at the loop, in words.

## Something must run out

The four questions end with progress. Without `#[total]` nobody asks it, and this is more
dangerous than it sounds. Here are the last lines of a search in a sorted list. We will look at
the whole function at the end of the chapter:

```rattle
if here < price {
    low = middle;
} else {
    high = middle;
}
```

Its contract says that a result is a place where the price stands, and that `None` means that the
price is not in the list. Both clauses are proved. We ran it, looking for a price that is not
there, and it did not come back until we stopped it. With `low = 2` and `high = 3` the middle is
2, and `low = middle` changes nothing.

The contract is not violated. "If the function returns" was the condition, and it does not
(Chapter 8). A test would find this mistake, if you call a test that never ends a finding.

A **measure** turns "it ends" into something that one can check turn by turn. It is a number that
is computed from the variables, with two properties: each turn makes it smaller, and it cannot get
smaller forever. The idea is older than nearly all programming languages. In 1949 Alan Turing gave
a talk on how to check a large routine. For the end of it, he said, the programmer should name "a
quantity which is asserted to decrease continually and vanish when the machine stops". In 1967
Robert Floyd made a method of it, together with the invariants.

In Rattle the measure is a natural number, and this supplies the second property. Below zero there
is nothing, so a measure of 730 allows at most 730 turns. An integer would not do, since one can
count down from 730 forever if there are negative numbers. Neither would a fraction: 1, one half,
one quarter, and so on, always smaller and never done. Lean is more generous and accepts, for
example, pairs in the order of a dictionary, in which the second number may jump up whenever the
first gets smaller.

Often the measure is the number of turns that are left, or an upper bound for it. For `total` it
was `length - i`. It need not be exact. `left` starts at 730 for our coins, and there are three
turns.

### Euclid's algorithm

Here is a loop in which nothing is counted:

```rattle
#[total]
pub fn gcd_loop(mut a: u32, mut b: u32) -> u32
    ensures { 0 < a → 0 < result }
{
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}
```

`b` becomes the remainder of a division by `b`, and a remainder is smaller than what one divides
by. So `b` itself is the measure. Nobody can say in advance how many turns there will be without
doing the calculation, and it does not matter.

```antt
abbrev pub gcd_loop {𝓁} : gcd_loop-given {𝓁, _}
gcd_loop = record {
  loop-b = λ now. 0 < now.args.a → 0 < now.a + now.b;
  loop-b-measure = λ now. now.b;
}
```

The invariant is for the small contract of this function: if `a` was positive at the call, one of
the two numbers always is.

### Functions that call themselves

Most people would write this function without a loop:

```rattle
#[total]
pub fn gcd(a: u32, b: u32) -> u32
    ensures { 0 < a → 0 < result }
    ensures { b ≡ 0 → result ≡ a }
{
    if b == 0 { a } else { gcd(b, a % b) }
}
```

What is its invariant? It has none, and it needs none. When `gcd` calls `gcd`, the compiler uses
the contract of the function for the inner call, as for every call. So the contract plays the part
of the induction hypothesis. That works if the contract is strong enough to prove itself, which is
the condition that we know from invariants, in another place.

But is that not circular? We use the contract of `gcd` in order to prove the contract of `gcd`. It
would be, without a measure. With one, the inner call is about a smaller problem, and the chain
ends somewhere. That is why the compiler insists:

```text
error: `gcd` is recursive and has to end, so it needs a size
 --> refused/ch11_recursion/src/lib.rt:4:1
  |
4 | pub fn gcd(a: u32, b: u32) -> u32 {
  | ^
    it may call itself
    a size is a ℕ, from its generics and arguments, that falls at each such call
```

The size stands in the same file as the invariants, and it is one line:

```antt
abbrev pub gcd-size : ℕ → ℕ → ℕ
gcd-size a b = b
```

Proofs in AnTT and Lean are such functions as well, and there no `#[total]` is needed, because
everything has to end. A proof that runs forever would prove anything (Chapter 3).

### When nobody knows

Take a number. If it is even, halve it. If it is odd, multiply it by three and add one. Repeat
until you are at 1:

```rattle
#[total]
pub fn collatz(mut n: u64) {
    while n > 1 {
        n = if n % 2 == 0 { n / 2 } else { n.wrapping_mul(3).wrapping_add(1) };
    }
}
```

```text
error: `collatz` has goals that proofs/ doesn't answer
 --> refused/ch11_collatz/src/lib.rt:5:1
  |
5 | pub fn collatz(mut n: u64) {
  | ^
```

The goal that stays open is `loop-n-smaller`. Does the loop always reach 1? For the numbers of
mathematics, this is the Collatz conjecture, and nobody has proved it or refuted it since the
1930s. All starts below $2^{71}$ have been tried, and they all get there (Barina, 2025).
(`wrapping_mul` is here so that overflow is not our problem. It makes this a slightly different
puzzle for very large numbers, about which nobody has promised anything either.)

The compiler does not say that the loop runs forever. It says that nobody has given it a reason
why it ends. This is the nature of the mark: `#[total]` is a statement about what we know, and not
only about the program. No method can decide for every program whether it ends. So any rule that
lets in only programs that end will also turn away some that do. The refused program is still a
good program without the mark, and then its contract reads "if it returns".

### Giving up on purpose

If a loop has no natural measure, you can give it one:

```rattle
#[total]
pub fn steps(mut n: u64, mut fuel: u32) -> Option<u32> {
    let mut steps = 0;
    while fuel > 0 {
        if n == 1 {
            return Some(steps);
        }
        n = if n % 2 == 0 { n / 2 } else { n.wrapping_mul(3).wrapping_add(1) };
        steps += 1;
        fuel -= 1;
    }
    None
}
```

```antt
abbrev pub steps {𝓁} : steps-given {𝓁, _}
steps = record {
  loop-fuel = λ now. now.steps + now.fuel ≡ now.args.fuel;
  loop-fuel-measure = λ now. now.fuel;
}
```

`fuel` gets smaller in every turn because we say so. The trick is honest as long as the result is
honest. The function now returns an `Option`, and `None` does not mean "it never gets to 1". It
means "not within this many turns". A caller who reads it as the former has a bug that no proof
will find, unless the contract says what `None` means. Exercise 6 begins with that.

Programs that talk to a network do this all the time and call it a timeout.

> [!TIP]
> Total does not mean fast. With `fuel` at four billion this function may run for a long while,
> and `coins` needs twenty million turns for the largest `u32`. A proof of termination excludes
> "forever" and nothing less.

## The same loop in Lean

Lean's logic has no loops, only functions. To translate a loop, make the variables that it changes
into arguments, and let the function call itself for the next turn:

```lean
/-- The loop. What it changes has become its arguments. -/
def coinsFrom (coins left : Nat) : Nat × Nat :=
  if left ≥ 200 then coinsFrom (coins + 1) (left - 200) else (coins, left)
termination_by left
decreasing_by omega

def coins (cents : Nat) : Nat × Nat := coinsFrom 0 cents
```

`termination_by` is the measure, and `decreasing_by` proves that it gets smaller. For many
functions Lean finds one or both by itself.

Where is the invariant? Try to prove the contract of `coins` directly, by induction on the amount:

```lean
/--
error: unsolved goals
case ind.isTrue
cents : Nat
ih : ∀ (m : Nat), m < cents → (coinsFrom 0 m).fst * 200 + (coinsFrom 0 m).snd = m
h✝ : cents ≥ 200
⊢ (coinsFrom (0 + 1) (cents - 200)).fst * 200 + (coinsFrom (0 + 1) (cents - 200)).snd = cents
-/
#guard_msgs in
example (cents : Nat) : (coins cents).1 * 200 + (coins cents).2 = cents := by
  unfold coins
  induction cents using Nat.strongRecOn with
  | _ cents ih =>
    unfold coinsFrom
    split
    · skip
    · omega
```

The message that we recorded shows where it gets stuck. The hypothesis `ih` speaks about loops
that start with 0 coins. After the first turn we have `0 + 1` of them, and about such a loop the
hypothesis says nothing. The theorem describes the beginning, and induction needs the middle. So
we prove more:

```lean
/-- For every place at which the loop may stand, and not only for its start. -/
theorem coinsFrom_all (coins left : Nat) :
    (coinsFrom coins left).1 * 200 + (coinsFrom coins left).2 = coins * 200 + left := by
  fun_induction coinsFrom coins left <;> omega

theorem coins_all (cents : Nat) : (coins cents).1 * 200 + (coins cents).2 = cents := by
  simp [coins, coinsFrom_all]
```

`coinsFrom_all` is a theorem about every number of coins and every rest. Its right-hand side,
`coins * 200 + left`, is our invariant. What a loop calls an invariant, a recursive function calls
a *generalized theorem*, and Chapter 6 had an example with `tally`. If you know how to find one,
you know how to find the other. The same thing happens to a compiler that is proved correct, and
Chapter 18 has that case.

The greatest common divisor goes the same way. Here Lean can say what the function is for, that
the result divides both numbers, and the proof follows the recursion:

```lean
def gcd (a b : Nat) : Nat :=
  if b = 0 then a else gcd b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt a (by omega)

theorem gcd_divides (a b : Nat) : gcd a b ∣ a ∧ gcd a b ∣ b := by
  fun_induction gcd a b with
  | case1 a => simp
  | case2 a b h ih => exact ⟨(Nat.dvd_mod_iff ih.1).mp ih.2, ih.1⟩
```

### As a loop after all

Lean programs may use `for` and `let mut`. This is notation, which is translated into functions:

```lean
def total (prices : List Nat) : Nat := Id.run do
  let mut total := 0
  for price in prices do
    total := total + price
  return total
```

To reason about it as a loop, there is `Std.Do` in Lean's standard library, with the tactic
`mvcgen`. It does what Rattle's compiler does. It walks through the program, asks for the
invariant of each loop, and leaves goals:

```lean
set_option mvcgen.warning false in
open Std.Do in
theorem total_is_sum (prices : List Nat) : total prices = prices.sum := by
  generalize h : total prices = result
  apply Id.of_wp_run_eq h
  mvcgen
  case inv1 => exact ⇓⟨place, total⟩ => ⌜total + place.suffix.sum = prices.sum⌝
  all_goals simp_all <;> omega
```

The invariant gets a `place` in the list, with a `prefix` that has been handled and a `suffix`
that has not. `total + place.suffix.sum = prices.sum` is the sentence that we wrote for Rattle's
`for`, in other letters. The option in the first line turns off a warning. In Lean 4.34.1 the
tactic says of itself that it is "experimental and still under development", and that production
projects should avoid it. Lean 4.35 already has a successor with the name `vcgen`. The idea will stay.
The spelling may not.

| | Rattle | Lean, recursion | Lean, `do` |
|---|---|---|---|
| invariant | a field `loop-x` in `proofs/Invariants.antt` | the theorem for every start | an argument for `mvcgen` |
| start | the goal `loop-x-init` | using the theorem for the real start | a goal |
| step | the goal `loop-x-preserved` | the inductive case | a goal |
| end | the goals of the contract | the base case | a goal |
| progress | `loop-x-measure`, goal `loop-x-smaller` | `termination_by`, `decreasing_by` | not needed for a list |

## Putting it together: looking up a price

Joshua Bloch, who wrote parts of Java's library, tells of the first lecture of an algorithms
course. The teacher was Jon Bentley, and the students had to write a binary search. Most of the
results were broken. "The key lesson", Bloch writes, "was to carefully consider the invariants in
your programs." So let us do that.

A price list is sorted. We look into the middle, and then only one half is of interest. Two
numbers, `low` and `high`, mark the part in which the price can still be:

```text
 0              low                high             length
 |   too small   |   not known yet   |   too large   |
```

This picture is the invariant. Everything before `low` is smaller than what we look for.
Everything from `high` on is larger. In the beginning, both outer parts are empty, so it is true.
In the end the middle part is empty, and the price is nowhere. In between, each look into the
middle moves one of the borders. And since `high - low` gets smaller, it ends.

```rattle
#[total]
pub fn find(prices: &[u32], price: u32) -> Option<usize>
    requires sorted {
        (i j x y : ℕ) → HasAt prices.now i x → HasAt prices.now j y → i ≤ j → x ≤ y
    }
    ensures found { (i : ℕ) → result ≡ Some i → HasAt prices.now i price }
    ensures absent { result ≡ None → (i : ℕ) → HasAt prices.now i price → ⊥ }
{
    let mut low = 0;
    let mut high = prices.len();
    while low < high {
        let middle = low + (high - low) / 2;
        let here = prices[middle];
        if here == price {
            return Some(middle);
        }
        if here < price {
            low = middle + 1;
        } else {
            high = middle;
        }
    }
    None
}
```

```antt
abbrev pub find {𝓁} : find-given {𝓁, _}
find = record {
  loop-low = λ now.
      now.high ≤ length now.prices.now
      × ((i x : ℕ) → HasAt now.prices.now i x → i < now.low → x < now.price)
      × ((i x : ℕ) → HasAt now.prices.now i x → now.high ≤ i → now.price < x);
  loop-low-measure = λ now. now.high - now.low;
}
```

(`HasAt xs i x` says that `xs` has `x` at place `i`.) The three lines are the bound of `high`, the
left part and the right part of the picture. The bound is the one that everybody forgets, because
it is obvious. The compiler asks for it as soon as you write `prices[middle]`.

With this invariant, the tactic proves all eleven goals: both clauses on both ways out, the index,
two sums, a difference, and the three about the loop. We gave it one lemma, that a place without
an element is past the end of the list. It is worth pausing over this. What goes wrong in a binary
search is always at the borders, and each of these mistakes is now an open goal:

- `low = middle` is the loop that hangs. The goal is `loop-low-smaller`.
- `high = middle - 1` skips a place that nobody has looked at, namely `middle - 1`. The goal is
  `loop-low-preserved`. There is a second one, `overflow_sub-high`, for the case that `middle` is
  0.

### The bug that a proof had missed

Bloch's story goes on. In 2006 he had to report that his own binary search in Java's library was
broken, after about nine years. So was the one in Bentley's book, which Bentley had proved
correct. This was the line:

```rattle
/// With numbers of 32 bits, as in the textbooks.
#[total]
pub fn middle(low: u32, high: u32) -> u32
    requires { low ≤ high }
    ensures { low ≤ result × result ≤ high }
{
    (low + high) / 2
}
```

The middle of two numbers is their sum, divided by two. If the array has a billion elements or
more, the sum may not fit into a number of 32 bits. The proof in the book was right, about numbers
of any size. The program had others. It was a proof about a different program, which is what the
third part of this book was written against. Rattle has no way to overlook it, since the sum is a
goal:

```text
goal overflow_add-result, line 61 : (args.low + args.high) < (2 ^ 32)
-- The hypotheses hold, and the goal fails, where it asks for `Prim.Native.Nat.◌<◌ (Prim.Native.Nat.◌+◌ known.args.low known.args.high) (Prim.Native.Nat.◌^◌ 2 32)`, at `known.args.low`
-- = `2147483648`, `known.args.high` = `2147483648`
```

Now a small surprise. Write `(low + high) / 2` into the function `find` above, where the numbers
are of type `usize` and the list is a slice of prices. It is accepted. The compiler knows that
such a slice never takes up more than half of the address space, so two of its places can always
be added. The careful form `low + (high - low) / 2` is a habit for the general case, and here you
may go without. This is the other side of asking for reasons. Sometimes there is one.

## Common confusions

**"The invariant is what the loop achieves."** It is what is true at every arrival, also at the
first, when nothing has been achieved. What the loop achieves follows from the invariant together
with the failed test.

**"The test belongs in the invariant."** The invariant is checked before the test. `low < high` is
false when the loop ends, so it cannot be part of it. `low ≤ high` could be.

**"A stronger invariant is harder to prove."** You have to prove more, and you may also assume
more at the beginning of each turn. Often the stronger sentence is the only one that can be
proved.

**"A wrong invariant is dangerous."** It is refused. A wrong *contract* is dangerous.

**"My loop obviously ends, so I can leave `#[total]` away."** Then the measure is easy as well.
Without the mark, a loop that hangs keeps every promise.

**"The measure is the number of turns."** It is at least that number, and it may be much larger.

## Summary

- An invariant is a sentence that is true each time the program arrives at the loop. It is the
  induction hypothesis of a proof over the number of turns.
- To find one, take the postcondition and replace a constant by a variable that arrives at it.
- A loop has four questions: start, step, end, progress. The name of the failed goal says which
  one is open.
- After a loop, only the invariant and the failed test are known. An impossible counterexample
  shows what the invariant forgot to say.
- A measure is a natural number that gets smaller with every turn. Without it, a contract holds
  only if the function returns.
- A recursive function uses its own contract as the hypothesis, and a size keeps this from being
  circular.
- `#[total]` says that somebody knows why the program ends. If nobody does, fuel makes it end, and
  the result has to admit it.

## Exercises

1. Write the table of the first section for `total` with the prices 1250, 480 and 350. Add a
   column for `sum (drop i prices)` and one for the invariant.
   *Hint:* there are four arrivals.
2. Write `product(price: u32, count: u32) -> u32`, which adds `price` to a total `count` times,
   and prove that it returns `price * count`. What does the contract have to require?
   *Hint:* count down. The missing part is `price * left`.
3. In `Invariants.antt` of `ch11_total`, change the measure of `total` to `length now.prices`, and
   then to `now.i`. Predict the goal that fails before you run it. Would anything fail if
   `#[total]` were not there?
   *Hint:* for each of them, compare the number before and after one turn.
4. Write `first`, which looks for a price in a list that is not sorted and returns the first place
   at which it stands. Prove the clauses `found` and `absent` of `find`.
   *Hint:* the picture has two parts now. For `absent`, the tactic needs the same lemma as our
   search.
5. Prove in Lean that `(coinsFrom coins left).2 < 200`. Why does this theorem need no
   generalization?
   *Hint:* the proof is one line. Look at which arguments the statement mentions.
6. Give `steps` a clause that says something about a number that is already 1: with fuel, the
   result is `Some 0`. Then extend the invariant until it is proved.
   *Hint:* what is known of `n` and `steps` at each arrival, if the first `n` was 1? And how does
   `None` get excluded?
7. Many textbooks let `high` be the *last* place that is still possible, begin with
   `prices.len() - 1`, and loop while `low <= high`. Write it that way with the right invariant.
   Which goals stay open, and for which two inputs?
   *Hint:* a `usize` has no `- 1`. One of the two lists is very short.
