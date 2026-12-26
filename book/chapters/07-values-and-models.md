<!-- verified: rattle 3237c14 -->
# Chapter 7 · Values and Their Models

A `Vec<u32>` is three machine words and a block of memory somewhere else. A proof about sorting
has no use for any of that. It wants to say that the output is a permutation of the input, and
permutations are about lists. Between the three words and the list stands a function that nobody
runs: the one that says which list these words stand for.

Every method for verifying programs has this function, under one name or another: abstraction
function, representation relation, view, model. It is easy to overlook, because a good one feels
obvious. A `u8` stands for a natural number, a `Vec` for a list. We have used both since Chapter 2
without a word about it.

It deserves a chapter because all that you prove is about the model. What the model leaves out, no
contract can mention, and no proof will notice. That is a blessing when you write a contract,
since nobody wants to read about capacities and addresses. It is a danger when you read one, since
a contract does not tell you what it cannot see. At the end of this chapter there is a function
that promises to return its first argument, returns the second, and gets a verdict.

There is also a question about time. A number stands for itself, today and tomorrow. What does a
`&mut u32` stand for, when the point of having one is that the number will change?

**In this chapter you will learn:**

- what a model is, and which models Rattle gives to the types you know
- how a contract speaks of a value that changes: before, and when the borrow ends
- why `&mut T` needs two values and `&T` needs one
- how to choose the model of a type of your own, and what a bad choice looks like
- whether you have to trust a model
- what models forget, and what `≡` then means
- how to recognize the same idea in Lean, Verus and Creusot

## What does a byte stand for?

Here is a contract that looks too simple to be worth a second look:

```rattle
#[total]
pub fn average(x: u8, y: u8) -> u8
    ensures { result ≡ (x + y) / 2 }
{
    ((x as u16 + y as u16) / 2) as u8
}
```

In the contract, `x` and `y` are not bytes. They are natural numbers, and `+` is the addition of
natural numbers, which has no upper end. For 200 and 100, `(x + y) / 2` is 150. In the body, `x`
and `y` are bytes, and their sum would not fit into one. So the body goes by way of `u16`. The
program prints 150.

Now suppose that somebody writes the body in the way that the contract suggests:

```rattle
#[total]
pub fn average(x: u8, y: u8) -> u8
    ensures { result ≡ (x + y) / 2 }
{
    (x + y) / 2
}
```

The same characters stand twice, once above the brace and once below, and they mean different
things. Rattle refuses the function, for this goal:

```text
  args : { x : ℕ; y : ℕ; }
  ranges : { x : args.x < (2 ^ 8); y : args.y < (2 ^ 8); }
goal overflow_add-result, line 8 : (args.x + args.y) < (2 ^ 8)
  -- change the statement, or bring in a hypothesis that rules out the values shown — `grind_qf`: the goal does not follow.
  -- The hypotheses hold, and the goal fails, where it asks for `Prim.Native.Nat.◌<◌ (Prim.Native.Nat.◌+◌ known.args.x known.args.y) (Prim.Native.Nat.◌^◌ 2 8)`, at `known.args.x` = `255`
  -- `known.args.y` = `1`
```

`args` shows what the proof sees: two natural numbers. `ranges` shows what became of the bytes.
That `x` was a `u8` has turned into a fact about a number, `args.x < 2 ^ 8`, and the fact stands
among the things that are known. So a `u8` is seen as a number *and* a bound. And what the
addition needs is a bound as well, on the sum. With 255 and 1 there is none.

This is the first use of a model: **clauses calculate in mathematics, and code calculates on a
machine**. A clause cannot overflow. A whole class of mistakes in specifications is gone, those
where the specification wraps around in the same way as the code and both agree on nonsense.

It has a price. There are no negative natural numbers, so subtraction stops at zero:

```rattle
#[total]
pub fn after_discount(price: u32, discount: u32) -> u32
    ensures { result ≡ price - discount }
{
    if discount < price { price - discount } else { 0 }
}
```

This one is proved, and for a price of 300 and a discount of 500 it returns 0. The contract reads
like "the price minus the discount". For a large discount it says something else, that the guest
pays nothing. Perhaps that is what you want. But whoever reads the clause as an equation about
money will also believe that `result + discount ≡ price`, and this is false. Chapter 19 collects
such cases. The remedy is always the same: write the sum, `result + discount ≡ price`, and let the
refusal tell you which precondition is missing.

### A table of models

| Rust type | What a clause sees | What it does not see |
|---|---|---|
| `u8` … `u128`, `usize` | a natural number, with a bound | the width |
| `i8` … `i128`, `isize` | an integer, with two bounds | the width |
| `bool` | a `Bool` | nothing is lost |
| `Vec<T>`, `&[T]` | the list of the models of its elements | the capacity, the address |
| a struct | a record of its fields | how it lies in memory |
| `&T` | the value that it points to | the address |
| `&mut T` | two values | the address |
| `Cell<T>`, `RefCell<T>`, `Mutex<T>` | nothing about the contents | the contents |
| your own type | what you say | what you leave out |

The third column is where the interest lies, and we will come back to it. The width of an integer
is a harmless loss, since the bound tells you the same. The last two rows are less harmless.

Note that models are built from models. A `Vec<Vec<u8>>` is seen as a list of lists of numbers. If
you give your own type a model, then a `Vec` of that type is a list of what you said.

## A reference in time

Take a function that changes something:

```rattle
#[total]
pub fn add_tip(bill: &mut u32, tip: &u32)
    requires { bill.old + tip.now < 2 ^ 32 }
    ensures { bill.new ≡ bill.old + tip.now }
{
    *bill += *tip;
}
```

A contract speaks about two moments here, the one when the function is called and the one when it
is done. `bill` is a single variable in the program, and it needs two names in the contract.
Rattle calls them `bill.old` and `bill.new`.

`tip` is a shared reference. While somebody holds a `&u32`, nobody can change the number behind
it. So there is only one value to speak about, and it is called `tip.now`. This is the reason why
`&T` needs one value and `&mut T` needs two, and it is not a rule of Rattle's. It is the rule of
the borrow checker, shared or mutable and never both, seen from the side of the specification
(TPO, Chapter 26).

The contract of `push` in Rattle's library has the same form (a fragment, Apache 2.0):

```rattle
pub fn push(&mut self, value: T)
    ensures { self.new ≡ self.old ++ [ value ] }
```

The whole method in one line, and there is nothing in it about growing, copying or freeing. All of
this happens. None of it is visible in a list.

### When the borrow ends

`new` deserves a second look. In `add_tip` it is the value when the function returns. But look at
this one:

```rattle
#[total]
pub fn last(shares: &mut [u32]) -> &mut u32
    requires { 0 < length shares.old }
    ensures value { HasAt shares.old (length shares.old - 1) result.old }
    ensures writes_back { shares.new ≡ set shares.old (length shares.old - 1) result.new }
{
    let end = shares.len() - 1;
    &mut shares[end]
}
```

`last` lends one place of the slice to its caller. When it returns, nothing has changed. The
caller will write something there, later, by way of the reference that they got. What is
`shares.new`? If it were the value on return, it would be `shares.old`, and the caller would learn
nothing about what their own writing does to the slice.

So `new` means the value **when the borrow ends**. For `add_tip` this comes down to the same
thing. For `last` the borrow of the slice goes on for as long as the result is in use, and it ends
when that ends:

![Two references in time. The slice is lent, and its new value is settled when the lent place is given back.](../images/ch07-borrow.svg)

Read the two clauses with this picture. `value` is about the left side: the last place holds
`result.old`. (`HasAt xs i x` says that the list `xs` has `x` at position `i`.) `writes_back` is
about the right side: when all is over, the slice is what it was, with `result.new` in its last
place. (`set xs i x` is the list `xs` with `x` at position `i`.) When `last` returns, neither
`shares.new` nor `result.new` is known. But the equation between them is, and that is what a
caller needs.

Here is the caller:

```rattle
#[total]
pub fn tip_from_last(shares: &mut [u32], tip: u32)
    requires { 0 < length shares.old }
    requires { get_or shares.old (length shares.old - 1) 0 + tip < 2 ^ 32 }
    ensures {
        shares.new ≡ set shares.old (length shares.old - 1)
            (get_or shares.old (length shares.old - 1) 0 + tip)
    }
{
    *last(shares) += tip;
}
```

(`get_or xs i 0` is the element at position `i`, or 0 if there is none.) The body is one
statement, the contract talks about the whole slice, and Rattle's default tactic proves it, with
the larger set of lemmas about elements that is called `with_elements`. The program tips a hundred
cents on `[334, 333, 333]` and prints:

```text
[334, 333, 433]
```

### What a caller learns, and when

To see how the pieces fit, break the program. In this version the tip replaces the share, with `=`
where `+=` should be:

```rattle
#[total]
pub fn tip_from_last(shares: &mut [u32], tip: u32)
    requires { 0 < length shares.old }
    requires { get_or shares.old (length shares.old - 1) 0 + tip < 2 ^ 32 }
    ensures {
        shares.new ≡ set shares.old (length shares.old - 1)
            (get_or shares.old (length shares.old - 1) 0 + tip)
    }
{
    *last(shares) = tip;
}
```

The refusal lists everything that is known at the end of the function. Three of its lines tell the
story of the borrow:

```text
borrow-last : { new : List ℕ; length : length borrow-last.new ≡ length args.shares.old; }
end-value : last.result.new ≡ args.tip
end-shares : args.shares.new ≡ borrow-last.new
```

The first line comes from the call. We lend the slice, and from then on there is a list
`borrow-last.new`, about which nothing is known but its length. The second is from the end of the
inner borrow: what was written last through the reference is `args.tip`. The third is from the end
of our own: `shares.new`, which our caller waits for, is the list that came back from `last`.

Between the first and the second stands the contract of `last`, which is left out here and
connects `borrow-last.new` with `last.result.new`. Put the three together and you get a slice
whose last place holds the tip. The goal asks for the old share plus the tip. So the message
contains the mistake, if you know which line to look at: `end-value` says what the program really
wrote.

You will meet these names in every refusal about a mutable reference. `borrow-f` is what `f` was
lent, `end-x` is what is known when `x` is given back.

### Which of the two was it?

Which place does a function lend? With `last` it was always the same one. The next example decides
while it runs. It is from the paper on *RustHorn*, a verifier of 2020 from which many later ones
have taken their view of references. The paper begins with a version in C style, to show what one
has to find out about pointers. In Rattle it looks like this:

```rattle
/// Lends the larger of the two numbers.
#[total]
pub fn larger_mut<'a>(x: &'a mut u32, y: &'a mut u32) -> &'a mut u32
    ensures { specs.LendsLarger x y result }
{
    if *x < *y { y } else { x }
}
```

```rattle
#[total]
pub fn differ(mut x: u32, mut y: u32) -> bool
    requires { (x < 2 ^ 31) × (y < 2 ^ 31) }
    ensures { result ≡ true }
{
    *larger_mut(&mut x, &mut y) += 1;
    x != y
}
```

`differ` adds one to the larger of two numbers, by a reference that might point to either, and
claims that the numbers are different afterward. They are: the larger one has grown, and if they
were equal, one of them has. To prove it for a program with pointers you have to follow the
pointer. Here a contract does it:

```antt
-- `lent` is one of the two, and the other one stays as it is.
abbrev pub LendsLarger : (x y lent : MutValue ℕ) → Type 0
LendsLarger x y lent =
    ((x.old < y.old) × (lent.old ≡ y.old) × (y.new ≡ lent.new) × (x.new ≡ x.old))
    ⊎ ((y.old ≤ x.old) × (lent.old ≡ x.old) × (x.new ≡ lent.new) × (y.new ≡ y.old))
```

Two cases, joined by `⊎`, which is the "or" of Chapter 3. In each, one of the two is lent: its old
value is the old value of the result, and its new value is the new value of the result. The other
keeps its value. The contract does not say which case holds, because that depends on the numbers.
It says that there is no third.

There is no address anywhere. "Points to the same place" has become "has the same `old` and the
same `new`". This works because a `&mut` is never one of several. If `x` and the result could both
be used at the same time, an equation between their final values would be no substitute for
knowing that they are one place.

### The same in Lean

Lean has no references, and so it is a good place to ask what is left of one when the memory is
gone. There are two answers in use.

The first: a function that lends a place returns the value, *and a function that takes the value
back*.

```lean
/-- The larger number, and how to give it back. -/
def largerMut (x y : Nat) : Nat × (Nat → Nat × Nat) :=
  if x < y then (y, fun new => (x, new)) else (x, fun new => (new, y))

def differ (x y : Nat) : Bool :=
  let (lent, back) := largerMut x y
  let (x, y) := back (lent + 1)
  x != y

theorem differ_true (x y : Nat) : differ x y = true := by
  grind [differ, largerMut]
```

`largerMut` returns the larger number together with a function `back`. Give it the new value, and
it returns both numbers as they are after the borrow. `differ` calls the one, adds one, and calls
the other. This is how Aeneas translates Rust for Lean (Chapter 17). It is a program, and you can
run it.

The second answer is the one that Rattle and Creusot give. A borrow is a pair of values, and a
function that lends is a relation between such pairs:

```lean
/-- What one reference is about: the value now, and the value when the borrow ends. -/
structure Borrow where
  old : Nat
  new : Nat

/-- The contract of `larger_mut`, as Rattle's `specs.LendsLarger` states it. -/
def LendsLarger (x y lent : Borrow) : Prop :=
  (x.old < y.old ∧ lent.old = y.old ∧ y.new = lent.new ∧ x.new = x.old) ∨
  (y.old ≤ x.old ∧ lent.old = x.old ∧ x.new = lent.new ∧ y.new = y.old)

theorem differ_by_contract (x y lent : Borrow) (contract : LendsLarger x y lent)
    (written : lent.new = lent.old + 1) : x.new ≠ y.new := by
  grind [LendsLarger]
```

`LendsLarger` is Rattle's contract, almost letter for letter. The theorem does not mention a
function at all. From the contract, and from what the caller has written, it follows that the
numbers differ.

The two say the same:

```lean
/-- The function and the relation say the same. -/
theorem same_borrow (x y lent : Borrow) :
    LendsLarger x y lent ↔
      lent.old = (largerMut x.old y.old).1 ∧
      (x.new, y.new) = (largerMut x.old y.old).2 lent.new := by
  grind [LendsLarger, largerMut]
```

`lent.new` on the right is the argument of `back`. In the first style it is supplied when the
borrow ends. In the second it has a name from the start, and becomes known when the borrow ends. A
function that waits for its argument, and an equation with an unknown: these are two ways to talk
about something that has not happened yet.

### Talking about the future

Is it safe to name a value that does not exist yet? In general it is not. If a running program
could look at `place.new` and then write something else, we would have a value that differs from
itself:

```lean
/-- Nobody can write a value that is one more than itself. -/
theorem no_such_future (place : Borrow) : place.new ≠ place.new + 1 := by
  omega
```

A contract that promises `place.new ≡ place.new + 1` can never be kept, and a contract that
*requires* it can never be called. So it proves everything and says nothing. Rattle does not let
you read `new` where it could only be wishful thinking:

```rattle
#[total]
pub fn set_to_five(place: &mut u32)
    requires { place.new ≡ 5 }
    ensures { place.new ≡ 5 }
{
}
```

```text
error: this kind of clause can't read a parameter's `new`; its value at the call is `old`
 --> refused/ch07_future/src/lib.rt:5:1
  |
5 | pub fn set_to_five(place: &mut u32)
  | ^
```

If this were accepted, `set_to_five` would have nothing to do. Its caller would have to prove that
the place will hold 5, before the function has run. The caller cannot do that, and the author of
the function would not find out before somebody tried to call it.

> [!WARNING]
> This check reads the text of the clause. Rattle's threat model warns that it misses unusual
> spellings, such as `( x ).new`. So when you review a contract, look for `new` in a `requires`
> yourself.

In the literature a name for a future value is called a **prophecy**. The idea is older than Rust.
Martín Abadi and Leslie Lamport introduced prophecy variables in 1988, in a paper about proving
that one description of a system implements another. Lamport explains them as the mirror image of
a variable that records the past: this one "predicts the future instead of remembering the past".
*RustHorn* applied the idea to borrows. What makes it safe there is the borrow checker. While the
slice is lent, no code can look at it, so no code can catch the contract with a value that has not
been written yet.

Rattle's contracts read as if `new` were a prophecy. Its logic does without. The authors write
that a `&mut` "has a ghost name that tracks its value" and that its "lender learns the last value,
with no prophecy". What the refusal above has shown you is exactly this: `end-value` is a fact
that *arrives* when the borrow ends. For writing and reading contracts it makes no difference.
Chapter 17 compares the systems, and Chapter 12 has more on ghost names.

## Models of your own

A till holds coins. For simplicity there are two kinds, and it counts them:

```rattle
#[derive(Drop)]
pub struct Till {
    cents: u32,
    euros: u32,
}

impl Model for Till {
    ghost Value = { ℕ };
    ghost Till = { λ cents euros. cents + 100 * euros };
}
```

The `impl Model` says how contracts see a `Till`. `Value` is the type of the model, here the
natural numbers. The line below, which has the name of the struct, is the function: it takes the
fields and returns the value. It is the function from the opening of this chapter, the one that
nobody runs. It exists in proofs only, and leaves no trace in the program.

For an enum there is one such line for each variant. For a generic type the model may mention the
parameter. This is how a linked list in one of Rattle's test programs gets the model that you
would expect (a fragment, Apache 2.0):

```rattle
impl<T> Model for Node<T> {
    ghost Value = { List T };
    ghost Node = { λ item next. item ∷ specs.items next };
    // …
}
```

From now on a `Till` *is* a number, as far as contracts are concerned:

```rattle
impl Till {
    #[total]
    pub fn new() -> Till
        ensures { result ≡ 0 }
    {
        Till { cents: 0, euros: 0 }
    }

    #[total]
    pub fn put_euro(&mut self)
        requires { self.old + 100 < 2 ^ 32 }
        ensures { self.new ≡ self.old + 100 }
    {
        self.euros += 1;
    }

    #[total]
    pub fn put_cents(&mut self, count: u32)
        requires { self.old + count < 2 ^ 32 }
        ensures { self.new ≡ self.old + count }
    {
        self.cents += count;
    }

    #[total]
    pub fn amount(&self) -> u32
        requires { self.now < 2 ^ 32 }
        ensures { result ≡ self.now }
    {
        self.cents + 100 * self.euros
    }
}
```

`put_euro` says `self.new ≡ self.old + 100`. Neither `cents` nor `euros` occurs in a contract. A
client can work with these four contracts and nothing else:

```rattle
#[total]
fn morning() -> u32
    ensures { result ≡ 250 }
{
    let mut till = Till::new();
    till.put_euro();
    till.put_cents(50);
    till.put_euro();
    till.amount()
}
```

Rattle proves `morning` from the contracts of the methods. It does not look into their bodies, nor
at the fields. Two euros and fifty cents are 250.

### What cannot be seen

Coins run out. Once in a while somebody takes a hundred cents from the till and puts a euro in:

```rattle
impl Till {
    /// Takes a hundred cents out and puts a euro in.
    #[total]
    pub fn change(&mut self) -> bool
        requires { self.old < 2 ^ 32 }
        ensures { self.new ≡ self.old }
    {
        if self.cents < 100 {
            return false;
        }
        self.cents -= 100;
        self.euros += 1;
        true
    }
}
```

The contract says that the till is the same afterward: `self.new ≡ self.old`. The fields are not
the same. The amount is. A client that has proved something about the till need not think again
after a call to `change`.

![Below, the till's fields change with each call. Above, the model stays the same for change and grows by 100 for put_euro.](../images/ch07-square.svg)

The picture is the whole theory. Below are the states of the program, above are their models. A
method is right if both ways around its square lead to the same place: first the step of the
program and then the model, or first the model and then the step that the contract describes.
Clients live on the upper level. The proof of each method, once, connects the two.

The method is usually traced back to C. A. R. Hoare's *Proof of Correctness of Data
Representations*, of 1972. In Lean it needs no special support, since the model is an ordinary
function that you write next to the structure:

```lean
structure Till where
  cents : Nat
  euros : Nat

/-- The abstraction function: which amount these coins stand for. -/
def Till.amount (till : Till) : Nat := till.cents + 100 * till.euros

def Till.putEuro (till : Till) : Till := { till with euros := till.euros + 1 }

/-- Takes a hundred cents out and puts a euro in. -/
def Till.change (till : Till) : Till :=
  if till.cents < 100 then till
  else { cents := till.cents - 100, euros := till.euros + 1 }

theorem putEuro_amount (till : Till) : till.putEuro.amount = till.amount + 100 := by
  grind [Till.putEuro, Till.amount]

theorem change_amount (till : Till) : till.change.amount = till.amount := by
  grind [Till.change, Till.amount]
```

The difference is that Lean lets you look at both levels at any time. You may state that `change`
does change the till:

```lean
/-- Without the abstraction function, the difference can be stated. -/
theorem change_is_seen : ∃ till : Till, till.change ≠ till :=
  ⟨⟨100, 0⟩, by simp [Till.change]⟩

/-- No function of the amount gives the number of euro coins. -/
theorem euros_not_in_amount :
    ¬ ∃ f : Nat → Nat, ∀ till : Till, till.euros = f till.amount := by
  intro ⟨f, always⟩
  have all_cents : 0 = f 100 := always ⟨100, 0⟩
  have one_euro : 1 = f 100 := always ⟨0, 1⟩
  omega
```

In a clause of Rattle, the first of these cannot be said. `self` *is* its model there, and the two
tills are one number.

### One model, two tills

The amount can be stored directly. Here are two structs with the same model:

```rattle
#[derive(Drop)]
pub struct Coins {
    cents: u32,
    euros: u32,
}

impl Model for Coins {
    ghost Value = { ℕ };
    ghost Coins = { λ cents euros. cents + 100 * euros };
}
```

```rattle
#[derive(Drop)]
pub struct Plain {
    total: u32,
}

impl Model for Plain {
    ghost Value = { ℕ };
    ghost Plain = { λ total. total };
}
```

A trait describes what they have in common. In Rust that is a list of signatures. In Rattle a
signature comes with its contract, and a trait can have ghost members, which each `impl` defines:

```rattle
pub trait Till {
    ghost amount: { Self → ℕ };

    fn put_euro(&mut self)
        requires { amount self.old + 100 < 2 ^ 32 }
        ensures { amount self.new ≡ amount self.old + 100 };

    fn total(&self) -> u32
        requires { amount self.now < 2 ^ 32 }
        ensures { result ≡ amount self.now };
}
```

A client is written once, for all tills:

```rattle
fn two_euros<T: Till>(till: &mut T) -> u32
    requires { T-Till.amount till.old + 200 < 2 ^ 32 }
    ensures { result ≡ T-Till.amount till.old + 200 }
{
    till.put_euro();
    till.put_euro();
    till.total()
}
```

It prints 200 for both. More to the point, `two_euros` is *proved* once, for every type that will
ever implement this trait, including those that nobody has written yet. Every `impl` has to keep
the trait's contract, in terms of its own `amount`. (`T-Till.amount` is the way to write "the
`amount` of `T`, as a `Till`".) This is what you hope for when you write a trait in Rust and
describe in a comment what the methods should do.

### Too poor, too rich

How do you choose a model? There are two ways to go wrong.

**A model can be too poor.** The till counts its euro coins, so a method that returns their number
is easy to write. What should it promise? A clause can speak about the till only by the amount, so
let us try the amount divided by 100:

```rattle
/// How many euro coins there are.
#[total]
pub fn euros(&self) -> u32
    ensures { result ≡ self.now / 100 }
{
    self.euros
}
```

```text
fields_of-self : { cents : ℕ; euros : ℕ; is : args.self.now ≡ Till-make-Till fields_of-self.cents fields_of-self.euros; }
goal returns, line 22 : ⟦result ≡ self.now / 100⟧ where self = args.self, result = fields_of-self.euros
-- at `Prim.Native.Nat.◌/◌ known.args.self.now 100` = `1`, `known.args.self.now` = `100`, `known.fields_of-self.euros` = `0`, `known.fields_of-self.cents` = `100`, `Prim.Native.Nat.◌%◌ known.args.self.now 100` = `0`
```

The first of these lines shows how a proof sees a till with a model. There are two numbers,
`cents` and `euros`, and one equation: together they make `self.now`. The last line has a
counterexample. The amount is 100, there are 100 cents in the till, and no euro.

No other formula would do better. The number of euro coins is not a function of the amount, and
Lean can prove that there is none. It is the theorem `euros_not_in_amount` above: a till with a
hundred cents and a till with one euro have the same amount, so a function of the amount gives
both the same answer, and one of them is wrong. If you need this method and want to say something
about it, the model has to change, to a pair of numbers for example. A receipt that is seen as its
total has the same illness: you can never show that it lists the right lines.

**A model can be too rich.** The richest is the one that you get if you say nothing. Without an
`impl Model`, a struct is seen as the record of its fields. Then contracts have to speak about
fields:

```rattle
#[derive(Drop)]
pub struct Till {
    cents: u32,
    euros: u32,
}

impl Till {
    #[total]
    pub fn put_euro(&mut self)
        requires { self.old.euros + 1 < 2 ^ 32 }
        ensures { self.new.euros ≡ self.old.euros + 1 }
    {
        self.euros += 1;
    }
}

#[total]
pub fn cents_of_seven() -> u32
    ensures { result ≡ 7 }
{
    let mut till = Till { cents: 7, euros: 0 };
    till.put_euro();
    till.cents
}
```

`put_euro` says what happens to the euros. The refusal comes from the client, who put seven cents
into the till and wants to know that they are still there:

```text
goal returns, line 26 : ⟦result ≡ 7⟧ where result = borrow-put_euro.new.cents
  -- change the statement, or bring in a hypothesis that rules out the values shown — `grind_qf`: the goal does not follow.
  -- The hypotheses hold, and the goal fails, where it asks for `Rattle.ch07_fields.contracts.cents_of_seven-ensures-as-written {𝓁} record {} known.this-call known.borrow-put_euro.new.cents`
  -- at `known.borrow-put_euro.new.cents` = `8`, `known.borrow-put_euro.new.euros` = `1`
```

The counterexample has eight. Of course `put_euro` does not add a cent, but its contract does not
say so, and a caller knows only the contract. The missing clause,
`self.new.cents ≡ self.old.cents`, is called a **frame condition**: it says what stays as it is.
With ten methods and ten fields there will be many of them, and all are about things that did not
happen. With a model there is one equation for the whole, `self.new ≡ self.old + 100`, and nothing
is left to be said.

There is a second reason against a rich model. The fields are private, and the contracts have
published them. Whoever replaces the two counters by a single amount has to change all contracts,
and all proofs of all clients.

So the rule is the one that you know from designing an interface: *a model should contain what
clients need, and no more*. If two values should be interchangeable for every client, they should
have the same model. If some client has to tell them apart, they should not. Chapter 14 comes to
the same point from the theory of types. There one can glue values together that differ in a way
that does not matter, and the result is called a quotient. A model saves you the trouble: you
compare numbers in which the difference does not occur.

### Does a model have to be trusted?

The model is a claim: this struct stands for that number. Nothing in the program checks it. What
if it is wrong? Try it. Write `10 * euros` instead of `100 * euros` in the `impl Model`, and
Rattle refuses `put_euro`, `amount` and `change`. Write a model that is always 0, and it refuses
every method that takes a till. The reason is that the contracts tie the model to numbers that the
program computes. `amount` returns a `u32`, and nobody can choose what a `u32` stands for. If the
model and the fields disagree, `result ≡ self.now` is false.

Look at the contract of `morning` once more: `result ≡ 250`. There is no till in it. Its proof
uses the till's model on the way, and by then the model has done its work. For this theorem you
need not trust the model, and need not even read it. A wrong one cannot make a wrong theorem about
`morning`. It only makes the proof fail.

It is different for a contract that mentions a till. `ensures { self.new ≡ self.old }` means what
the model says that it means. If you read it without the `impl Model`, you may believe that
`change` does nothing at all. And with the model that is always 0, this equation would be `0 ≡ 0`
for any body whatsoever. The model is part of the statement.

So when you review a crate, take the contracts of its public functions and look at the types in
them. Those that come from the library have the models of the table. For every other one, find the
`impl Model` and read it. It stands in `src/`, among the code, and not in `specs/`, where you look
for definitions. It is easy to miss.

## What a model forgets

Chapter 6 said that equal means indistinguishable. For a clause we can now make this precise:
**`a ≡ b` says that `a` and `b` have the same model**. Whatever the model forgets, `≡` does not
see. Here are three cases, and they are in the order of how much they should worry you.

**Two buffers.**

```rattle
pub fn buffers() -> (Vec<u8>, Vec<u8>)
    ensures { result.0 ≡ result.1 }
{
    (Vec::new(), Vec::with_capacity(1000))
}
```

One has room for nothing, the other for a thousand bytes. The program prints their capacities,
`0 and 1000`. The function promises that they are equal, and it is proved. Both are the empty
list, and that is right. Capacity is a matter of speed, and no result depends on it. This is a
model that forgets what it should. The library even has a method that returns the capacity. All
that it promises is a number that is not below the length, for the reason that you have seen: the
capacity is not a function of the list.

**Two tills.** Let us ask Rattle for `==`, in the usual way:

```rattle
#[derive(Drop, PartialEq)]
pub struct Till {
    cents: u32,
    euros: u32,
}
```

```text
error: `.cents` projects from a record, but this has type `Till-Value`
 --> refused/ch07_compare/src/lib.rt:6:1
  |
6 | pub struct Till {
  | ^
```

The message is clumsy, and what it means is worth knowing. The derived `==` compares field by
field. But in Rattle the trait `PartialEq` has a contract, and it says that the answer is a
function of the two *models* (a fragment, Apache 2.0):

```rattle
fn eq(&self, other: &Self) -> bool
    ensures { result ≡ eq self.now other.now };
```

Here `eq` is a ghost member, a function on models. So the derive tries to find `.cents` in the
model, which is a number and has no such field. Suppose that it were accepted. Then there would be
two tills that are equal in every contract, and for which `==` returns `false`. A client could
prove that two tills are the same, compare them, and get the wrong answer. If you want `==` for
tills, it has to compare amounts, and an exercise asks you to write that function.

You know this rule from Rust, where it is a sentence in the documentation: values that are equal
must have equal hashes, and an `Ord` must agree with `Eq`. Rattle turns the sentence about `==`
into something to prove.

**Two cells.** This function has a contract, a proof and a verdict:

```rattle
#[total]
pub fn first(one: Cell<u32>, two: Cell<u32>) -> Cell<u32>
    ensures { result ≡ one }
{
    two
}
```

It promises `one` and returns `two`. The program calls it with cells that hold 1 and 2:

```text
Verdict: the bytes of ch07_cells are verified.
2
exit status 0
```

No step in the proof is wrong. A clause sees nothing inside a `Cell`, so any two cells of the same
type have the same model, and `result ≡ one` is true of both. Rattle's threat model says so and
has this same example. The list of such types is long: `Cell`, `RefCell`, `OnceCell`, `Mutex`,
`RwLock`, `OnceLock`, the atomics and some others, "even as a field". So a struct with a `Cell` in
it is affected as well.

There is a good reason for it. What is in a `Cell` can change behind a shared reference. A fact
about it, once proved, could be out of date after the next call of anything. So clauses are silent
about it, and silence is honest. What is dangerous is that the clause does not *look* silent. It
looks like the strongest promise that one can make. If you rely on what is inside a cell or a
lock, you need other means, invariants that hold whenever somebody looks. Chapter 13 is about
them.

The three cases are one. The capacity, the kinds of coins and the contents of the cell are all
missing from the models. In the first case nobody cares, in the second the compiler noticed, and
in the third nobody will tell you. So the question to ask of every `≡` in a contract is: *what
does equality see, for this type?*

## The same idea elsewhere

Once you know what to look for, you will find it in every tool. Here is the till for Verus:

```rust
pub struct Till {
    cents: u32,
    euros: u32,
}

impl View for Till {
    type V = nat;

    closed spec fn view(&self) -> nat {
        (self.cents + 100 * self.euros) as nat
    }
}

impl Till {
    pub fn put_euro(&mut self)
        requires old(self)@ + 100 < 0x1_0000_0000,
        ensures final(self)@ == old(self)@ + 100,
    {
        self.euros += 1;
    }
}
```

Verus calls the model a `View`. `V` is its type, `view` is the function, and `till@` is short for
`till.view()`. The two values of a `&mut` are `old(self)` and `final(self)`. `closed` means that
other modules know that there is such a function and do not see its body. In Rattle, a contract
cannot name the fields of such a type at all, as the derived `==` has shown.

There is one difference that matters when you read contracts. In Verus the value and its view are
two things, and you write `@` when you mean the view. So both equalities can be stated:

```rust
proof fn same_amount_other_coins(some: Till, other: Till)
    requires
        some.cents == 100 && some.euros == 0,
        other.cents == 0 && other.euros == 1,
    ensures
        some@ == other@,
        some != other,
{
}
```

Verus's answer to this file is short, and it covers the function `change`, too, which is not shown
here:

```text
verification results:: 4 verified, 0 errors
```

`some != other` compares the structs, `some@ == other@` the amounts. In Rattle a type with an
`impl Model` has only the second. That makes contracts shorter, and it makes the question at the
end of the last section more important. In Verus the `@` reminds you that you are looking at a
view. In Rattle nothing does.

| | the model of a type | how a contract writes it | `&mut`, before and after |
|---|---|---|---|
| Rattle | `impl Model for T` | `x` itself, `x.now` | `x.old`, `x.new` |
| Verus | `impl View for T` | `x@` | `old(x)`, `final(x)` |
| Creusot | `impl View for T` | `x@` | `*x`, `^x` |
| Aeneas | the type in Lean; more if you define it | `x.val` for a number | an argument, a result, and a function that takes a value back |
| Lean | a function that you write | `amount till` | two variables |

Chapter 17 runs the middle three on the bill of Chapter 1.

## Common confusions

**"In `ensures`, a parameter `x` is what the variable holds at the end."** It is the argument, as
it was at the call. `differ` has `mut x: u32` and changes it, and its contract could still only
speak about the number that came in. Only a `&mut` has a `new`, because only there does somebody
else see the change.

**"`new` is the value when the function returns."** It is the value when the borrow ends. The two
differ as soon as a function hands the borrow on, in its result.

**"A model is a simplified copy that the program keeps."** Nothing is kept. The model is computed
by a function that exists in proofs only. A till with a model has the same bytes as one without.

**"`self.new ≡ self.old` means that nothing happened."** It means that nothing happened which a
client's contracts could describe. `change` moves coins.

**"The more a model contains, the stronger the contracts."** The more it contains, the more every
contract has to say. A clause that is missing for a field that you did not need is still missing.

**"A model that forgets something is wrong."** All of them forget. It is wrong if it forgets
something that a client relies on, and only you know what that is.

## Summary

- A model is a function from a program's values to mathematics. Contracts speak about its results,
  and about nothing else.
- Clauses calculate with natural numbers and lists. They do not overflow, and subtraction stops at
  zero.
- `&T` has one value, `x.now`. `&mut T` has two: `x.old` at the call, and `x.new` when the borrow
  ends.
- A function that lends a place relates the new value of the whole to the new value of the part.
  When the borrow ends, the caller learns the second and gets the first.
- `impl Model` gives a type of yours a model. Methods are proved against the fields, once, and
  clients see only the model.
- A model that is too poor makes useful methods impossible to describe. One that is too rich turns
  private fields into promises, and needs frame conditions.
- You need not trust a model that occurs only in proofs. A model that occurs in a contract is part
  of the statement, and you have to read it.
- `≡` in a contract means "has the same model". For a `Cell` that means nothing at all.

## Exercises

1. Write the contract of `swap(x: &mut u32, y: &mut u32)`, and a function that calls it twice and
   promises that nothing has changed. How much of the body of `swap` does the second proof need?
   *Hint:* four values occur, two for each reference. No `requires` is needed.
2. Write a body for `change` that does the opposite, takes a euro out and puts a hundred cents in,
   and keeps the contract as it is. Is there a body that does nothing at all and is accepted? What
   would you have to change so that a contract can tell these three apart?
   *Hint:* the `requires` is enough for the addition of the cents. The contract is silent about
   the `bool`. Could it say anything about it, with this model?
3. Repair the till without a model, by a frame condition in the contract of `put_euro`. Then add a
   field `notes: u32` to the till, and count the clauses that you have to write, with a model and
   without.
   *Hint:* `×` joins two equations in one clause.
4. Add a method `euros_mut(&mut self) -> &mut u32` to the till of this chapter, which lends the
   counter of the euro coins. Its contract cannot mention the counter as a field. What can it say
   about the amount?
   *Hint:* `self.new` minus `self.old` is a hundred times something. Subtraction stops at zero, so
   write a sum on each side.
5. Write a method `same_amount` that compares two tills and promises
   `(result ≡ true) ↔ (self.now ≡ other.now)`. Then show in Lean that no contract in terms of the
   amounts could describe a function `same_coins`.
   *Hint:* the sum may need more than 32 bits. For Lean, follow `euros_not_in_amount`, and compare
   a hundred cents with themselves and with one euro.
6. In Lean, prove that whoever borrows and changes nothing gives back what was there:
   `(largerMut x y).2 (largerMut x y).1 = (x, y)`. State the same for the relation `LendsLarger`.
   Then do the same for a function of your own that lends the last element of a list.
   *Hint:* `grind` with the definition proves the first two. For the list, decide first what your
   function does with an empty one.
7. Take a type from a crate of yours that has private fields. Write down its model in one
   sentence. Then find two values that have the same model and different fields. Is there a public
   method that tells them apart? If so, which of the two is wrong, the method or the model?
   *Hint:* `Debug`, `capacity` and iteration order are the usual suspects.
