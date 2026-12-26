<!-- verified: rattle 3237c14 -->
# Chapter 8 · Contracts and Operators

In a debug build, Rust checks `a + b` for overflow and panics. In a release build it wraps.
Neither is what you meant. You meant that this sum fits, and usually you know why: the parts of a
bill cannot exceed the bill, and the bill was a `u32`. The reason is somewhere in your head. The
program does not contain it, the reviewer has to find it again, and whoever changes the program
next year will not know that there was one.

Rattle asks for that reason. Every `+` is a small claim, and so is every index, every division and
every `as u8`. Until all of them are proved, there is no executable.

That sounds unbearable, and for some programs it is. Two things make it bearable. Most of these
claims are linear arithmetic, which a tactic settles without being asked. And a claim that it
cannot settle is, surprisingly often, false.

Chapter 2 showed a few contracts and what the compiler does with them. This chapter looks at the
machinery. How do a body and a contract become a list of questions? Who has to answer which? And
what does a promise mean if the function never returns? The answers are more than fifty years old,
they are the same in every verifier, and they fit into two pages of Lean.

**In this chapter you will learn:**

- why an operator is a function with a `requires`
- how a compiler turns a body and a contract into a list of goals
- where to put the burden: on the caller, into the result, or into the body
- why a caller sees the contract and never the body, and what that costs
- the difference between "if it returns, then" and "it returns, and"
- how to make a contract stronger, one wrong program at a time

## An operator is a function

What is 200 plus 100, in a byte? Rust has five answers, and you can choose:

```rust
fn main() {
    let (food, drinks) = (200_u8, 100_u8);
    println!("wrapping:    {}", food.wrapping_add(drinks));
    println!("overflowing: {:?}", food.overflowing_add(drinks));
    println!("saturating:  {}", food.saturating_add(drinks));
    println!("checked:     {:?}", food.checked_add(drinks));

    panic::set_hook(Box::new(|_| {}));
    let sum = panic::catch_unwind(|| food + drinks);
    let answer = if sum.is_ok() { "a number" } else { "a panic" };
    println!("plain:       {answer}");
}
```

```text
wrapping:    44
overflowing: (44, true)
saturating:  255
checked:     None
plain:       a panic
```

The first four are methods whose names say what they do. The fifth is the one that everybody
writes, and its answer depends on how the program was compiled. This listing was compiled for
debugging. With `--release` the last line would say "a number", and the number would be 44.

In Rattle, the four methods are there as well, and they do the same. The operator is different.
`a + b` means the sum, the one from arithmetic, or it means nothing. You may write it only where
the sum exists. If we wrote the operator as a function, it would have this contract (which is only
a way to put it, not a listing from Rattle's library):

```rattle
fn add(a: u32, b: u32) -> u32
    requires { a + b < 2 ^ 32 }
    ensures { result ≡ a + b }
```

Below the braces, `+` is the machine's instruction. Inside them, it is the addition of natural
numbers (Chapter 7). The contract says when the two agree.

All the others follow the same pattern. Here are six functions, each with an operator that can go
wrong. They have no `requires`:

```rattle
#[total]
pub fn sum(food: u32, drinks: u32) -> u32 {
    food + drinks
}

#[total]
pub fn change(paid: u32, bill: u32) -> u32 {
    paid - bill
}

#[total]
pub fn share(total: u32, guests: u32) -> u32 {
    total / guests
}

#[total]
pub fn price(prices: &[u32], dish: usize) -> u32 {
    prices[dish]
}

#[total]
pub fn table_number(count: usize) -> u8 {
    count as u8
}

#[total]
pub fn flag(table: u32) -> u32 {
    1 << table
}
```

Rattle refuses all six. These are its questions, one for each:

```text
goal overflow_add-result, line 6 : (args.food + args.drinks) < (2 ^ 32)
goal overflow_sub-result, line 11 : args.bill ≤ args.paid
goal nonzero_div-result, line 16 : 0 < args.guests
goal in_bounds-prices, line 21 : args.dish < (length args.prices.now)
goal cast-result, line 26 : args.count < (2 ^ 8)
goal overflow_shl-result, line 31 : args.table < 32
```

Read them slowly, because this is nearly the complete list of what can go wrong in arithmetic, and
each line is a sentence that you have thought at some time. The sum fits. The bill is not more
than what was paid. There is at least one guest. The dish is on the menu. The number fits into a
byte. The shift is less than the width.

None of the six functions can answer its question, because the answer depends on the arguments. So
the question goes to the caller, and the way to send it there is a `requires`:

```rattle
#[total]
pub fn sum(food: u32, drinks: u32) -> u32
    requires { food + drinks < 2 ^ 32 }
    ensures { result ≡ food + drinks }
{
    food + drinks
}

#[total]
pub fn change(paid: u32, bill: u32) -> u32
    requires { bill ≤ paid }
    ensures { bill + result ≡ paid }
{
    paid - bill
}

#[total]
pub fn share(total: u32, guests: u32) -> u32
    requires { 0 < guests }
    ensures { result ≡ total / guests }
{
    total / guests
}
```

```rattle
#[total]
pub fn price(prices: &[u32], dish: usize) -> u32
    requires { dish < length prices.now }
{
    prices[dish]
}

#[total]
pub fn table_number(count: usize) -> u8
    requires { count < 256 }
    ensures { result ≡ count }
{
    count as u8
}

#[total]
pub fn flag(table: u32) -> u32
    requires { table < 32 }
{
    1 << table
}
```

Compare the clauses with the goals. They are the same sentences. For a function that consists of
one operator, this is what a precondition is: the open goal, handed on.

One table for the record, with what Rust does in the same place:

| You write | Rust, debug | Rust, release | Rattle asks for |
|---|---|---|---|
| `a + b`, `a - b`, `a * b` | panics | wraps | a proof that the result fits |
| `a / b`, `a % b` | panics if `b` is 0 | the same | a proof that it is not |
| `a << n` | panics if `n` is too large | uses the low bits of `n` | a proof that it is not |
| `a[i]` | panics | panics | a proof that `i` is within bounds |
| `n as u8` | cuts bits off | the same | a proof that there are none to cut |

The last row deserves attention. In the other rows Rust notices the mistake, at least in a debug
build. A lossy `as` it lets pass in silence, in any build. It is the only one of the five that no
test run with checks will ever report.

### What is not in the executable

A proved operation needs no check, so there is none. `prices[dish]` compiles to a load from
memory, without a comparison and without a branch to a panic. This is the reward for the proof,
and it is the reason why Chapter 2 warned about unproved builds. If you ask the compiler to skip
the proofs, it does not put the checks back in. It runs a program from which they have been
removed.

The dialect for ordinary Rust, in which files end in `.rs`, has the checks and needs no proofs.
There `a + b` is the fifth line of our listing in a debug build.

## Where goals come from

Take three lines:

```rattle
#[total]
pub fn halves(a: u32) -> u32
    ensures { result ≡ a }
{
    let half = a / 2;
    let rest = a - half;
    half + rest
}
```

They split an amount into two halves and add them up again. For odd amounts the second half is
larger by one. The contract says that nothing is lost. How do we check this, without running the
program for four billion values of `a`?

Read it from the end. After the last line the result has to be `a`. So *before* the last line,
`half + rest` has to be `a`, and it has to fit. When is that true after the second line, which
gives `rest` the value `a - half`? If before it `half + (a - half)` is `a`, and `half` is not more
than `a`. And when is that true after the first line? If the same holds with `a / 2` in place of
`half`.

| | What has to be true there |
|---|---|
| before `let half = a / 2` | `a / 2 ≤ a`, and `a / 2 + (a - a / 2)` fits and is `a` |
| before `let rest = a - half` | `half ≤ a`, and `half + (a - half)` fits and is `a` |
| before `half + rest` | `half + rest` fits and is `a` |
| after it | `result ≡ a` |

Read the table from the bottom to the top. In each step, a variable is replaced by what the line
above assigns to it, and the condition of the operator is added. At the top, the program is gone.
What remains speaks only of `a`, and it can be handed to a prover that has never heard of
programs.

This is called the **weakest precondition** of the program for the promise. "Precondition",
because it is what must be true at the start. "Weakest", because it asks for no more than
necessary: whenever the program does what we want, the condition holds. The idea is Edsger
Dijkstra's, from 1975. It is a *function*. It takes a program and a promise and computes a
proposition.

### The calculation, in Lean

Since it is a function, we can write it. First a language that is just large enough: numbers,
variables, three operators, assignment, sequence and `if`.

```lean
/-- The first number that does not fit. -/
abbrev limit : Nat := 2 ^ 32

/-- The variables of a program and what they hold. -/
abbrev Store := String → Nat

inductive Expr where
  | lit (n : Nat)
  | var (x : String)
  | add (a b : Expr)
  | sub (a b : Expr)
  | div (a b : Expr)

inductive Stmt where
  | set (x : String) (e : Expr)
  | seq (first second : Stmt)
  | ite (a b : Expr) (less otherwise : Stmt)
```

Then a machine that runs it. An operation without a result stops the machine, and `run` returns
`none`:

```lean
/-- A machine that stops at an operation without a result. -/
def Expr.eval (s : Store) : Expr → Option Nat
  | lit n => some n
  | var x => some (s x)
  | add a b => do
    let (m, n) := (← a.eval s, ← b.eval s)
    if m + n < limit then some (m + n) else none
  | sub a b => do
    let (m, n) := (← a.eval s, ← b.eval s)
    if n ≤ m then some (m - n) else none
  | div a b => do
    let (m, n) := (← a.eval s, ← b.eval s)
    if n ≠ 0 then some (m / n) else none

def Store.put (s : Store) (x : String) (n : Nat) : Store :=
  fun y => if y = x then n else s y

def Stmt.run : Stmt → Store → Option Store
  | set x e, s => do some (s.put x (← e.eval s))
  | seq first second, s => do second.run (← first.run s)
  | ite a b less otherwise, s => do
    if (← a.eval s) < (← b.eval s) then less.run s else otherwise.run s
```

(`←` takes the number out of an `Option`, as `?` does in Rust, and gives `none` if there is none.)

And here is the function that makes the goals:

```lean
/-- What has to be true for `e` to have a value for which `Q` holds. -/
def Expr.wp (s : Store) : Expr → (Nat → Prop) → Prop
  | lit n, Q => Q n
  | var x, Q => Q (s x)
  | add a b, Q => a.wp s fun m => b.wp s fun n => m + n < limit ∧ Q (m + n)
  | sub a b, Q => a.wp s fun m => b.wp s fun n => n ≤ m ∧ Q (m - n)
  | div a b, Q => a.wp s fun m => b.wp s fun n => n ≠ 0 ∧ Q (m / n)

/-- What has to be true before `c` so that it ends, and `Q` is true after it. -/
def Stmt.wp : Stmt → (Store → Prop) → Store → Prop
  | set x e, Q, s => e.wp s fun n => Q (s.put x n)
  | seq first second, Q, s => first.wp (second.wp Q) s
  | ite a b less otherwise, Q, s =>
    a.wp s fun m => b.wp s fun n =>
      (m < n → less.wp Q s) ∧ (¬ m < n → otherwise.wp Q s)
```

`Q` is what we want to be true afterward. For an expression, `Q` is a promise about a number, and
for a statement it is a promise about the variables. Go through the lines and look for the table:

- `add` wants the sum to be below the limit, *and* `Q` to hold for the sum. The first part is the
  operator's `requires`, the second is the use that we make of its `ensures`.
- `set x e` wants `Q` after the variable has got its new value. This is the replacement of a
  variable by an expression.
- `seq` calculates backwards. The promise for `first` is what `second` needs.
- `ite` has two implications. If the test is true, then what the first branch needs, and if it is
  false, then what the second needs.

There is no execution anywhere in `wp`. It takes the program apart once, line by line, and never
asks what `a` is.

Is it right? This is a question about two functions, `run` and `wp`, and we can prove the answer:

```lean
theorem Expr.wp_iff (s : Store) (e : Expr) (Q : Nat → Prop) :
    e.wp s Q ↔ ∃ n, e.eval s = some n ∧ Q n := by
  induction e generalizing Q with
  | lit n | var x => simp [Expr.wp, Expr.eval]
  | add a b ih₁ ih₂ | sub a b ih₁ ih₂ | div a b ih₁ ih₂ =>
    cases ha : a.eval s <;> cases hb : b.eval s <;> simp [Expr.wp, Expr.eval, *] <;> grind

theorem Stmt.wp_iff (c : Stmt) (Q : Store → Prop) (s : Store) :
    c.wp Q s ↔ ∃ t, c.run s = some t ∧ Q t := by
  induction c generalizing Q s with
  | set x e => simp [Stmt.wp, Stmt.run, Expr.wp_iff, Option.bind_eq_some_iff]; grind
  | seq first second ih₁ ih₂ =>
    simp [Stmt.wp, Stmt.run, ih₁, ih₂, Option.bind_eq_some_iff]; grind
  | ite a b less otherwise ih₁ ih₂ =>
    cases ha : a.eval s <;> cases hb : b.eval s <;> simp [Stmt.wp, Stmt.run, Expr.wp_iff, *]
    split <;> grind
```

`Stmt.wp_iff` says: the condition holds *if and only if* the program runs to its end and `Q` is
true there. From left to right, this is what makes the calculation trustworthy. Whoever proves the
condition need not run the program. From right to left, it says that the condition is the weakest.
If the program does what you want, the condition is true, so a goal that is false always points to
something that really goes wrong. The proof is a case distinction for each kind of statement, and
most of it is done by `simp` and `grind`.

Now the three lines:

```lean
open Expr Stmt in
def halves : Stmt :=
  seq (set "half" (div (var "a") (lit 2)))
  (seq (set "rest" (sub (var "a") (var "half")))
    (set "result" (add (var "half") (var "rest"))))

/-- What is left at the top of the program speaks of numbers only. -/
theorem halves_goal (s : Store) :
    halves.wp (fun t => t "result" = s "a") s ↔
      let a := s "a"
      2 ≠ 0 ∧ a / 2 ≤ a ∧ a / 2 + (a - a / 2) < limit ∧ a / 2 + (a - a / 2) = a := by
  simp [halves, Stmt.wp, Expr.wp, Store.put]

theorem halves_right (s : Store) (fits : s "a" < limit) :
    ∃ t, halves.run s = some t ∧ t "result" = s "a" := by
  rw [← Stmt.wp_iff, halves_goal]
  dsimp only
  omega
```

`halves_goal` shows what `wp` makes of the program. It is the first row of our table, with one
more condition for the division: 2 is not 0. There are no variables left except `a`, and no
program. `omega`, which knows linear arithmetic and nothing else, proves it. `halves_right` puts
the pieces together and says something about the *run*: there is a final state, and in it `result`
is `a`.

This is a complete verifier for a language of the size of a postcard. What Rattle, Verus and
Creusot do is larger by some orders of magnitude, since their languages have memory, borrows,
calls, loops, and generic types. The principle is the same.

### And in Rattle

Here are Rattle's goals for the three lines:

```text
goal overflow_sub-rest, line 9 : half.result ≤ args.a
goal overflow_add-result, line 10 : (half.result + rest.result) < (2 ^ 32)
goal returns, line 10 : ⟦result ≡ a⟧ where a = args.a, result = half.result + rest.result
```

Each condition stands alone here, with a name and a line. And they are not written in terms of
`a`. They speak of `half.result` and `rest.result`, the values that the first two lines have
computed. What is known of these values stands above the goal, as you have seen in many messages:
`half.result` is `a / 2`, because that is what the division ensures.

So Rattle goes *forward*. It walks through the body from the top, gives each new value a name,
notes what is known about it, and asks each question at the place where it arises. We went
backward and replaced names by expressions. Both ways ask the same questions. The forward way has
the advantage that the message looks like your program, with your names, in your order. You can
see it in the refusals of this chapter: the facts read like a log of the function.

Two things make this harder than our postcard. A branch doubles the number of ways through a
program, and five branches in a row make thirty-two. Rattle joins the ways after each `if` and
remembers a value with two cases, which is the `inl` and `inr` that you know from Chapter 2. And a
loop has no last line from which one could go backward, or as many as it has turns. For that we
need an idea, which gets a chapter of its own (Chapter 11).

## Three places for the burden

A question that a body cannot answer goes to the caller. But it need not. Take the price of a
dish:

```rattle
#[total]
pub fn price(prices: &[u32], dish: usize) -> u32
    requires { dish < length prices.now }
    ensures { HasAt prices.now dish result }
{
    prices[dish]
}
```

The caller has to prove that the dish is on the menu, and gets its price. (`HasAt xs i x` says
that the list `xs` has `x` at position `i`.) There are two other ways to write the function:

```rattle
#[total]
pub fn price_if_any(prices: &[u32], dish: usize) -> Option<u32>
    ensures { result ≡ get_elem? prices.now dish }
{
    if dish < prices.len() {
        return Some(prices[dish]);
    }
    None
}
```

```rattle
#[total]
pub fn price_or(prices: &[u32], dish: usize, otherwise: u32) -> u32
    ensures { result ≡ get_or prices.now dish otherwise }
{
    if dish < prices.len() { prices[dish] } else { otherwise }
}
```

Neither requires anything. `price_if_any` tells the caller whether there was a price. Its contract
is an equation with a function on lists, `get_elem?`, which returns an `Option` as well.
`price_or` has an answer for every question, and what the answer is for a dish that is not on the
menu is up to the caller.

All three contain the same line, `prices[dish]`, with the same goal, `dish < length prices.now`.
In the first, the goal is proved from the `requires`. In the other two it is proved from the test.
In the branch where `dish < prices.len()` has turned out to be true, it is a known fact. This is
worth stating as a rule: **a test in the program is how a fact gets into the proof.** Data from
outside, a line from a file, a number from a request, comes without any facts. The first function
that receives it cannot require anything, because there is nobody who could prove it. It has to
look. After it has looked, everybody behind it can require.

So a program with contracts has a shape. At the border there are functions that test and return an
`Option` or a `Result`. Inside there are functions that require. This is no different from what
good Rust programs do with types: parse once at the border, and pass on a type that shows that it
was done. A `requires` is a way to pass on facts for which nobody wants to invent a type.

Which of the three is right? Here is a way to decide:

| Put it | when | and the price is |
|---|---|---|
| in a `requires` | callers usually know it, or can find out once for many calls | every caller has a proof to do |
| in the result | only the function can find out, or the case is normal | every caller has a case to handle |
| in the body, with a default | there is an answer that is right for everybody | nobody will notice the case |

The third row is where mistakes hide. A free dish may be what the till should do when a number is
not on the menu. More likely it is not, and with `price_or(…, 0)` nothing will ever complain. A
`requires` is uncomfortable, and that is its merit.

The proofs of this crate need one lemma that Rattle's usual set does not have, that a list has
nothing beyond its end. Its whole `proofs` folder is this file:

```antt
from RattleGenerated.Prelude use ThisTarget
mod proofs ⦃this_target : ThisTarget⦄ where
from Rattle.core.specs.Lemmas.Auto use with_elements
from native.List use get_elem?-eq-none

pub ruleset default_tactic = (with_elements, get_elem?-eq-none)
```

A `ruleset` is a list of lemmas that a tactic may use. Here it is a set from Rattle's library and
one more. When a goal is true and the tactic does not find a proof, a line like this is often all
that is missing.

## Who proves what

A contract stands between two parties, and it is a wall as well as a bridge:

![Above the contract, the caller proves requires and may use ensures. Below it, the function may use requires and proves ensures.](../images/ch08-call.svg)

The caller proves the `requires` and may then use the `ensures`. The function does the reverse.
Chapter 5 said the same in the language of types. A contract is a function type, whose first
argument is evidence for the precondition and whose result contains evidence for the
postcondition. Each side is the consumer of what the other one produces.

The wall is what makes the method work for large programs. To check a caller, you need the
contracts of the functions that it calls, and not their bodies. A caller's proof cannot depend on
a body, because it has never seen it. So you may replace a body by a faster one, and as long as it
keeps the contract, no proof about any caller becomes wrong. It also means that a model that works
on one function needs one function and a few contracts in front of it, and not the whole program.

And a wall blocks the view. Here is a caller that is right, for a reason that you can see and
Rattle cannot:

```rattle
#[total]
pub fn half_price(price: u32) -> u32
    ensures { result ≤ price }
{
    price / 2
}

#[total]
pub fn two_for_one(price: u32) -> u32
    ensures { result ≤ price }
{
    half_price(price) + half_price(price)
}
```

Two for the price of one: half the price, twice, is not more than the price. Anybody who reads
both functions sees that it is true. The compiler refuses `two_for_one`. This is what it knows,
the goal, and what it found (with a few lines left out):

```text
half_price : { result : ℕ; ensures : { value : ⟦result ≤ price⟧ where price = args.price, result = half_price.result; }; range : half_price.result < (2 ^ 32); }
half_price-2 : { result : ℕ; ensures : { value : ⟦result ≤ price⟧ where price = args.price, result = half_price-2.result; }; range : half_price-2.result < (2 ^ 32); }
goal returns, line 15 : ⟦result ≤ price⟧ where price = args.price, result = half_price.result + half_price-2.result
-- at `known.half_price.result` = `1`, `known.half_price-2.result` = `1`, `known.args.price` = `1`
```

It says that `half_price(1)` might be 1. And according to the contract it might, since 1 is not
more than 1. That the body divides by two is on the other side of the wall.

You will meet this refusal more often than any other. The code is right, the promise is true, and
the proof fails because a function in between has said too little. Do not look for a cleverer
proof. Look at the contracts of the functions that were called, and ask which of them would have
to say more. Here it is one line:

```rattle
#[total]
pub fn half_price(price: u32) -> u32
    ensures { result ≡ price / 2 }
{
    price / 2
}

#[total]
pub fn two_for_one(price: u32) -> u32
    ensures { result ≤ price }
{
    half_price(price) + half_price(price)
}
```

With `result ≡ price / 2`, both goals are closed at once. The program prints 998 for a price of
999.

Is it a good idea to repeat the body in the contract? For a function of one line there is little
else to say. But notice the cost: a promise that says exactly what the body does can no longer be
kept by another body. If the shop should one day round half prices up, the callers would have to
be looked at again, and with `2 * result ≤ price` they would not. (Exercise 3 asks you to check
that this is enough.) What to promise is a decision about the future, as it is for any interface.
The advice of Chapter 7 for models holds here, too: what the callers need, and no more.

## If it returns

What do these two functions promise?

```rattle
pub fn lottery() -> u32
    ensures { (result ≡ 6) × (result ≡ 49) }
{
    loop {}
}

pub fn refund(total: u32) -> u32
    ensures { total < result }
{
    panic!()
}
```

The first returns a number that is 6 and also 49. The second returns more than it was given, every
time. Rattle proves both, and it is right to do so.

An `ensures` says what holds *if the function returns*. `lottery` runs forever, and `refund`
panics. There is no result about which anything false has been said. Such a contract is called
**partial**, because the promise covers a part of the possible runs, those that come to an end. In
terms of our Lean model:

```lean
/-- Partial correctness: if there is a result, `Q` holds of it. -/
def Partial (c : Stmt) (Q : Store → Prop) (s : Store) : Prop :=
  ∀ t, c.run s = some t → Q t

/-- A program that stops with an error keeps every promise of this kind. -/
theorem error_promises_all (c : Stmt) (s : Store) (stops : c.run s = none) :
    ∀ Q : Store → Prop, Partial c Q s := by
  simp [Partial, stops]
```

A program that stops with an error keeps every promise of this kind, whatever `Q` is. The `wp` of
our model was stricter. It said that there *is* a final state, and that `Q` holds there. This is
called **total** correctness. The two notions differ in one word, "if" or "and", and you should
know which of them you are reading.

In Rattle the mark decides. Without a mark, a contract is partial. `#[never_panics]` excludes one
way out, and `#[total]` excludes both. Here is what the compiler says to our two functions if they
are marked `#[total]`:

```text
goal loop-smaller, line 8 : (lottery.loop-measure { args = { }; }) < (lottery.loop-measure { args = { }; })
goal panic!abort-allowed, line 15 : (⟦⊤⟧) → (refund-panics_only_if this-call args.total)
-- The hypotheses hold, and the goal fails, where it asks for `⊥`, at `known.args.total` = `0`
```

For the loop, it wants a number that becomes smaller with each turn. The body of `loop {}` changes
nothing, so this number would have to be less than itself. For the panic, it wants to know when
the function may panic, and the answer that goes with `#[total]` is `⊥`: never.

Why is the weaker promise the default? Because the stronger one is sometimes wrong. A server
should not end. A program that waits for input may wait forever, and nobody can prove otherwise.
For such programs "if it returns" is all that there is, and Chapter 13 shows what one can say
about them instead. For everything else, and that is most functions, write the mark. A file can do
it once for all, with `#![total]` at its top. A missing `#[total]` is the cheapest way to get a
wrong function past a proof.

### One statement under all the clauses

The literature writes contracts as **triples**, $\{P\}\ c\ \{Q\}$, after C. A. R. Hoare, who
introduced them in 1969: from a state with `P`, the program `c` leads to a state with `Q`. You met
them in Chapter 12, or you will, with memory in the place of variables. `requires` and `ensures`
are `P` and `Q`, and whether the triple is partial or total has to be said in addition.

Rattle keeps the word. Below its clauses, every contract is one proposition about the *run* of the
function, and one can write this proposition directly. This is an example from Rattle's
documentation (Apache 2.0):

```rattle
fn divide(x: u8, y: u8) -> u8
    spec {
        λ run. total (λ _ _ _. no_effects) (λ _ _ y. 0 < y) run (λ _ x y result. result ≡ x / y)
            × partial (λ _ _ _. any_effects) (λ _ _ _. ⊤) run (λ _ _ y _. 0 < y)
    }
```

Leave out the parts about effects, which belong to Chapter 13. Then there are two triples, joined
by "and". If `y` is positive, the function ends, and returns the quotient. And from any state,
*if* it returns, then `y` was positive. This is the contract of a division that panics for 0. It
says more than one `requires` could: callers who know that `y` is positive get a total function,
and all others may call it too, and learn something if they get an answer.

You will rarely write a `spec`. It is good to know that it is there, for two reasons. The clauses
are notation, and the notation has one meaning. And "this function is verified" always means the
same: this proposition about its runs has a proof.

### What total does not mean

Total does not mean fast. It does not mean that the program will not run out of stack, and
Rattle's documentation says that no contract rules this out. Nor does it say how long the function
takes. "It ends" means after finitely many steps, and that can be longer than you will wait.

## Putting it together

Let us write a contract from nothing. Two guests share a bill, and the function returns two
shares. A name and two types are not much:

```rattle
pub fn split_two(total: u32) -> (u32, u32)
```

Which programs fit? All that return two numbers, and those that return nothing. The method is
this: look for a wrong program that the contract accepts, and add a clause that refuses it. Then
start again. Here are five rounds, all of them proved by Rattle, and every body is wrong:

```rattle
pub fn draft_1(total: u32) -> (u32, u32) {
    panic!()
}

#[total]
pub fn draft_2(total: u32) -> (u32, u32) {
    (0, 0)
}

#[total]
pub fn draft_3(total: u32) -> (u32, u32)
    ensures all { result.0 + result.1 ≡ total }
{
    (0, total)
}

#[total]
pub fn draft_4(total: u32) -> (u32, u32)
    ensures all { result.0 + result.1 ≡ total }
    ensures order { result.1 ≤ result.0 }
{
    (total, 0)
}

#[total]
pub fn draft_5(total: u32) -> (u32, u32)
    ensures order { result.1 ≤ result.0 }
    ensures close { result.0 ≤ result.1 + 1 }
{
    (total / 2, total / 2)
}
```

1. No contract at all, and a function that never returns. The answer is `#[total]`.
2. Now it returns, and everybody eats for free. The money has to add up.
3. It adds up, and the second guest pays everything. We decide that the first guest pays at least
   as much as the second.
4. So the first guest pays everything. The shares have to be close.
5. While we were busy with fairness, we lost the first clause, and with it a cent. This round is
   there because it happens. A contract that is edited gets weaker as easily as stronger.

The last contract has all clauses:

```rattle
#[total]
pub fn split_two(total: u32) -> (u32, u32)
    ensures all { result.0 + result.1 ≡ total }
    ensures order { result.1 ≤ result.0 }
    ensures close { result.0 ≤ result.1 + 1 }
{
    let second = total / 2;
    (total - second, second)
}
```

The program prints what the bodies return for a bill of 1,001 cents, without the first, which
would panic:

```text
(0, 0)
(0, 1001)
(1001, 0)
(500, 500)
(501, 500)
```

Now turn it around. Take the five bodies and give each of them the last contract. Rattle refuses
all five, and it names the clause that each of them breaks (these are the goals, the rest is left
out):

```text
goal panic!abort-allowed, line 9 : (⟦⊤⟧) → (draft_1-panics_only_if this-call args.total)
goal returns-clause-all, line 18 : ⟦result.0 + result.1 ≡ total⟧ where total = args.total, result = (0, 0)
goal returns-clause-order, line 27 : ⟦result.1 ≤ result.0⟧ where result = (0, args.total)
goal returns-clause-close, line 36 : ⟦result.0 ≤ result.1 + 1⟧ where result = (args.total, 0)
goal returns-clause-all, line 45 : ⟦result.0 + result.1 ≡ total⟧ where total = args.total, result = (args.total / 2, args.total / 2)
```

This is why the clauses have names. `returns-clause-close` is a better message than "the
postcondition fails". It tells a reader, or a model, what is wrong with a program.

How do we know when to stop? None of *our* wrong programs gets through any more, which is not the
same as none. For this small contract there is a better answer. The three clauses leave no choice
at all: if the shares add up to the total, and the first is equal to the second or one more, then
there is exactly one pair of numbers. So every program with this contract returns the same as
every other one. Chapter 19 makes a method out of this question, and does it for the bill with any
number of guests.

Look at what we have *not* written. The contract does not say how to calculate the shares. It
contains no division. Three sentences, each about something that a guest would check, and the
function follows from them.

## Common confusions

**"`requires` is checked when the function is called."** It is proved when the program is built,
and nothing is left of it afterward. If the caller cannot prove it, there is no program.

**"A strong `requires` makes a function safe."** It makes a function rarely callable. The
strongest one is `⊥`, and with it every body is right, because nobody can ever call it
(Exercise 4).

**"The compiler should look into the body, it is right there."** It could, for a small program.
Then every change to a body would be a change for all its callers, and a proof about the top of
the program would go through all of it.

**"A weakest precondition is a weak contract."** Weak is good here. It is the smallest demand
under which the program works. A *postcondition* should be strong, and a precondition weak.

**"The function is verified, so it ends."** Only if it says `#[total]`. Look for the mark before
you look at the clauses.

**"Overflow does not concern me, my numbers are small."** Then you know a bound, and you can write
it down. If you hesitate over which bound to write, you have found the thing that did not concern
you.

## Summary

- `a + b` is a call with a precondition. So are `a[i]`, `a / b` and `a as u8`. A proved operation
  has no check in the executable.
- A verifier turns a body and a contract into propositions that do not mention the program.
  Backward, this is the weakest precondition. Rattle collects facts forward, and asks the same
  questions.
- The calculation fits into two pages of Lean, with a proof that it is right and that it asks for
  no more than necessary.
- A burden can go to the caller, into the result, or into the body. Data from outside has to be
  tested once, and the test is what makes a fact.
- A caller knows the contract and nothing else. If a true statement cannot be proved, some
  contract in between has usually said too little.
- `ensures` holds *if* the function returns. `#[total]` adds that it does.
- To strengthen a contract, look for a wrong program that it accepts. Stop when the result is
  determined, or when you can say which freedom is left and why.

## Exercises

1. Two numbers can be exchanged without a third variable: `x = x + y; y = x - y; x = x - y`.
   Calculate backward which condition the program needs. Then write it in the language of this
   chapter and let Lean confirm it, and as a function of Rattle with two `&mut u32`.
   *Hint:* the promise mentions the old values, so give them names. Two of the three conditions
   follow from the first.
2. Write `percent(price: u32, rate: u32) -> u32` with the contract `result ≡ price * rate / 100`.
   What has to be required? Find a body for which `rate ≤ 100` is enough.
   *Hint:* it is not the result that does not fit. For the second body, calculate in `u64`, and
   see which goals the two conversions leave.
3. Replace the contract of `half_price` by `2 * result ≤ price`. Is `two_for_one` still proved?
   Which other bodies does `half_price` allow now?
   *Hint:* the caller adds two results of the same function, but it does not know that they are
   equal.
4. Give `refund` the mark `#[total]`, keep its body `panic!()`, and find a `requires` with which
   Rattle accepts it. Who can call it? How would you notice such a contract in a review?
   *Hint:* from something false, everything follows. Try to write a caller.
5. Add a statement `stop` to the language, which ends the program with an error. What is its `wp`?
   Extend the proof of `wp_iff`.
   *Hint:* for which promises does `stop` run to its end? One line for each definition and one for
   the proof.
6. `within(x, low, high)` returns the number between `low` and `high` that is nearest to `x`.
   Start with "the result lies between them" and "if `x` lies between them, it is `x`". Find a
   wrong body that both clauses accept, and finish the contract. Is the result determined?
   *Hint:* the two clauses say nothing about an `x` that lies outside.
