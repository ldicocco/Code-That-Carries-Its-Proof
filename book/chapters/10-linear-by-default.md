<!-- verified: rattle 3237c14 -->
# Chapter 10 · Linear by Default

A guest pays with a voucher. The till takes it, and the voucher has to be marked as used. If
somebody forgets that, the guest can pay with it again next week. In Rust you would make `Voucher`
a type that is neither `Copy` nor `Clone`, so that nobody can use it twice. That is half of the
wish. The other half, that somebody *must* use it, is something that Rust cannot express. You can
write `#[must_use]`, which is a warning, and `let _ =` silences it.

TPO explained why. The values of Rust may be used *at most* once. In the words of logic, its type
system is affine. It drops one of the two structural rules, the one that lets you use something
twice, and it keeps the other, which lets you throw something away. A linear system drops both,
and every value is used exactly once. TPO treated linear types as the road that Rust did not take.

Rattle takes it. A type about which you say nothing is linear. That it may be thrown away is
something that you have to ask for, with `#[derive(Drop)]`.

This is the smallest of Rattle's extensions, and it needs no proofs at all. The rules are checked
by the front end, as the borrow checker checks its own, and a program that breaks them has no
goals, because it is not a program. For code that is written by a machine it may be the most
useful of all. A forgotten case is the typical mistake of such code, and here forgetting is an
error.

**In this chapter you will learn:**

- the two structural rules, and which languages keep which
- why `Drop` in Rattle is a permission first and a destructor second
- how a value ends that may not be dropped
- why the early return through `?` is where it matters most
- what a type parameter may and may not do
- what linearity does not promise, with a leak that is entirely legal

## At most once, exactly once

Logic has rules that are so natural that one rarely mentions them. If you have a fact, you may use
it twice, and you may also not use it. The two are called **contraction** and **weakening**. Read
as programs, they are two functions, and in Lean you can write both for every type:

```lean
/-- Contraction: a value is used twice. -/
def twice (x : α) : α × α := (x, x)

/-- Weakening: a value is not used at all. -/
def never (_ : α) : Unit := ()
```

For facts and numbers this is right. For a voucher both are wrong. `twice` is a guest who pays
with the same voucher two times, and `never` is a cashier who puts it into a pocket.

A type system can refuse either rule, which gives this table. It is the one from TPO, Chapter 21,
with Rattle's names:

| | may be used twice | may be thrown away | in Rust | in Rattle |
|---|---|---|---|---|
| unrestricted | yes | yes | `T: Copy` | `T: Copy` |
| affine | no | yes | every other type | `T: Drop` |
| linear | no | no | | a type that says nothing |

There is a fourth combination, values that may be copied but not thrown away, which logicians call
relevant. It has found few uses in programming, and neither language has it.

Lean has only the first row. A theorem about vouchers in Lean has to speak about lists of vouchers
and state that each one occurs once, which we will do at the end of this chapter. Rust has two
rows. Rattle has all three, and the difference to Rust is only in what happens if you do not say
anything.

Try the two rules in Rattle, for any type `T`, and a third function for good measure:

```rattle
pub fn discard<T>(value: T) {}

pub fn double<T>(value: T) -> (T, T) {
    (value, value)
}

pub fn first<T, U>(pair: (T, U)) -> T {
    pair.0
}
```

Rust refuses only `double`. Rattle refuses all three:

```text
error: a value that can't be dropped is lost here; pass it on, or give its type `Drop` by a derive or a bound
 --> refused/ch10_generic/src/lib.rt:4:29
  |
4 | pub fn discard<T>(value: T) {}
  |                             ^^

error: this value may have been moved
 --> refused/ch10_generic/src/lib.rt:7:5
  |
7 |     (value, value)
  |     ^^^^^^^^^^^^^^

error: a value that can't be dropped is lost here; pass it on, or give its type `Drop` by a derive or a bound
  --> refused/ch10_generic/src/lib.rt:10:39
   |
10 | pub fn first<T, U>(pair: (T, U)) -> T {
   |                                       ^
```

The first and the last message are the ones that you will meet. *A value that can't be dropped is
lost here.* `T` stands for every type, and some types may not be thrown away. The function `first`
loses the second half of the pair, which does not look like throwing something away, and it is.
Rust would call the destructor of a `U` at this point and not mention it.

### Drop is a permission

In Rust, `Drop` is a trait that few types implement. It means "run this before the value goes
away". That a value *may* go away is not a trait, since it is true of all.

In Rattle the trait answers the prior question. `T: Drop` says that a `T` may go out of scope.
Whether something runs at that moment is secondary. `#[derive(Drop)]` gives a type the behavior
that all types have in Rust, with the fields dropped one after the other, and a handwritten
`impl Drop` adds a destructor.

So where a Rust programmer reads `T: Drop` as "`T` has a destructor", which is almost never a
useful bound, a Rattle programmer reads it as "I may forget a `T`". With it, `discard` is
accepted, and `first` with `U: Drop`. The bound tells the caller something that was invisible
before: this function throws away one of its arguments.

## Using a voucher up

If a value may not go out of scope, there has to be another end for it. Otherwise nobody could
ever finish a program. In Rattle the end is a **pattern that names every field**:

```rattle
/// Says nothing about `Drop` or `Copy`, so it is linear.
pub struct Voucher {
    cents: u32,
}

impl Model for Voucher {
    ghost Value = { ℕ };
    ghost Voucher = { λ cents. cents };
}
```

```rattle
impl Voucher {
    #[total]
    pub fn sell(cents: u32) -> Voucher
        ensures { result ≡ cents }
    {
        Voucher { cents }
    }

    /// The only way to get rid of a voucher.
    #[total]
    pub fn redeem(self, till: &mut u32)
        requires { till.old + self < 2 ^ 32 }
        ensures { till.new ≡ till.old + self }
    {
        let Voucher { cents } = self;
        *till += cents;
    }

    /// Changes one voucher into two.
    #[total]
    pub fn split(self, first: u32) -> (Voucher, Voucher)
        requires { first ≤ self }
        ensures { (result.0 ≡ first) × (result.0 + result.1 ≡ self) }
    {
        let Voucher { cents } = self;
        (Voucher { cents: first }, Voucher { cents: cents - first })
    }
}
```

`let Voucher { cents } = self;` takes the voucher apart. After this line there is no voucher any
more, only a number, and numbers are `Copy`. Now remember privacy. The field `cents` is private,
so only this module can write the pattern. For everybody else there are two ways to get rid of a
voucher, `redeem` and `split`, and the second one gives you two new ones.

So the module decides what "used" means. It is not a flag that someone has to set, and not a
method that the documentation asks you to call. It is the only way out.

And at the exit stands a contract. `redeem` ensures that the till has grown by the value of the
voucher. The type system says that this happens exactly once for each voucher. Neither of the two
could say it alone. Without the contract, `redeem` could forget the money. Without linearity,
nobody would have to call `redeem`. Together they make this true:

```rattle
/// Two guests share a voucher. The till gets all of it.
#[total]
pub fn evening(cents: u32, first: u32) -> u32
    requires { first ≤ cents }
    ensures { result ≡ cents }
{
    let mut till = 0;
    let voucher = Voucher::sell(cents);
    let (mine, yours) = voucher.split(first);
    mine.redeem(&mut till);
    yours.redeem(&mut till);
    till
}
```

### Five ways to lose it

Here is what people do to vouchers, in five functions, four of which lose one:

```rattle
pub fn forget(voucher: Voucher) {}

pub fn silence(voucher: Voucher) {
    let _ = voucher;
}

pub fn overwrite(place: &mut Voucher) {
    *place = Voucher { cents: 0 };
}

pub fn redeem_twice(voucher: Voucher) -> (u32, u32) {
    (redeem(voucher), redeem(voucher))
}

/// The table may be unknown.
pub fn redeem_at(voucher: Voucher, table: Option<u8>) -> Option<(u8, u32)> {
    let table = table?;
    Some((table, redeem(voucher)))
}
```

Rust accepts four of the five. It warns about the first one, because the *variable* is unused, and
stops at `redeem_twice`. Rattle refuses all five. The most interesting message is about the last
one:

```text
error: a value that can't be dropped is lost here; pass it on, or give its type `Drop` by a derive or a bound
  --> refused/ch10_lost/src/lib.rt:29:17
   |
29 |     let table = table?;
   |                 ^^^^^^
note: the value is at refused/ch10_lost/src/lib.rt:28:18
   |
28 | pub fn redeem_at(voucher: Voucher, table: Option<u8>) -> Option<(u8, u32)> {
   |                  ^^^^^^^
```

It points at the question mark. `table?` returns early if there is no table, and at that moment
the function still holds a voucher. In Rust, it is dropped there. Nothing in the text tells you,
since the whole purpose of `?` is that you do not see the path that it creates.

In the other three, the place is where one would expect it: the end of the function, and the
assignment that overwrites a voucher.

> [!TIP]
> When a machine writes the code, the error is as valuable as the rule. "This value is lost here,
> and it came from there" is an exact description of a missing case, and it says where the case
> belongs.

### Enums and matches

An enum ends by a `match` in which every arm deals with what it contains. An arm with `_` would
lose it, so there it is refused. For an `Option<Voucher>` this has a consequence that takes some
time to get used to. `if let Some(voucher) = it { … }` without an `else` is fine, since the other
case, `None`, holds nothing. But `if it.is_none() { return; }` is not, although *you* know that
nothing is in it at this point. The compiler looks at the type of `it`, which is still an
`Option<Voucher>`.

What do you write if a case cannot happen? The arm still has a voucher in its hands.
`Some(_rest) => unreachable!()` is accepted, because it gives the voucher a name before the
program ends, and in total code you prove that the arm is never reached. `None => {}` costs
nothing, and `Some(_) => {}` is the mistake that the rule is there to find.

## A sale that must end

Vouchers are things. The same works for something that is not a thing, an activity that was begun
and has to be finished. A till opens a sale, adds dishes, and then the sale is either booked or
canceled. In Rust you would use a destructor for the case that somebody forgets:

```rust
/// A sale that is not booked when it goes out of scope.
struct Sale<'a> {
    till: &'a mut u32,
    cents: u32,
    booked: bool,
}

impl Sale<'_> {
    fn book(mut self) {
        *self.till += self.cents;
        self.booked = true;
    }
}

impl Drop for Sale<'_> {
    fn drop(&mut self) {
        if !self.booked {
            println!("nobody booked {} cents, so they are gone", self.cents);
        }
    }
}

fn serve(till: &mut u32, soup: Option<u32>, fish: Option<u32>) -> Option<()> {
    let mut sale = Sale {
        till,
        cents: soup?,
        booked: false,
    };
    sale.cents += fish?;
    sale.book();
    Some(())
}
```

If the fish has no price, `fish?` leaves the function, the destructor runs, and the sale is gone:

```text
nobody booked 650 cents, so they are gone
in the till: 2750
```

This is good Rust, and the way in which databases handle a forgotten transaction. It is also a
decision that is made at run time, at a place that nobody sees, by a method that cannot ask
anything and cannot return anything. Was it right to cancel? Perhaps the guest has eaten the soup.
The destructor does not know, and the person who wrote `fish?` did not notice that there was
something to decide.

In Rattle the sale has two ends, and one of them must be chosen:

```rattle
/// A sale that is not finished yet. It ends in `book` or in `cancel`.
pub struct Sale {
    cents: u32,
}

impl Model for Sale {
    ghost Value = { ℕ };
    ghost Sale = { λ cents. cents };
}

impl Sale {
    #[total]
    pub fn begin() -> Sale
        ensures { result ≡ 0 }
    {
        Sale { cents: 0 }
    }

    #[total]
    pub fn add(&mut self, price: u32)
        requires { self.old + price < 2 ^ 32 }
        ensures { self.new ≡ self.old + price }
    {
        self.cents += price;
    }

    #[total]
    pub fn book(self, till: &mut u32)
        requires { till.old + self < 2 ^ 32 }
        ensures { till.new ≡ till.old + self }
    {
        let Sale { cents } = self;
        *till += cents;
    }

    #[total]
    pub fn cancel(self) {
        let Sale { cents: _ } = self;
    }
}
```

![A sale begins, dishes are added, and it ends in book or in cancel. Leaving it by return or at the end of the scope is refused.](../images/ch10-ways-out.svg)

If a function leaves the scope with an open sale, the compiler refuses it at that line:

```rattle
pub fn serve(till: &mut u32, soup: Option<u32>) -> Option<()> {
    let mut sale = Sale { cents: 0 };
    sale.cents = soup?;
    book(sale, till)
}
```

```text
error: a value that can't be dropped is lost here; pass it on, or give its type `Drop` by a derive or a bound
  --> refused/ch10_sale/src/lib.rt:16:18
   |
16 |     sale.cents = soup?;
   |                  ^^^^^
note: the value is at refused/ch10_sale/src/lib.rt:15:13
   |
15 |     let mut sale = Sale { cents: 0 };
   |             ^^^^
```

The repair is to make the decision:

```rattle
/// A dish without a price cancels the sale.
#[total]
pub fn serve(till: &mut u32, soup: Option<u16>, fish: Option<u16>) -> bool
    requires { till.old < 2 ^ 31 }
    ensures { till.new < till.old + 2 ^ 17 }
    ensures { result ≡ false → till.new ≡ till.old }
{
    let mut sale = Sale::begin();
    let (Some(soup), Some(fish)) = (soup, fish) else {
        sale.cancel();
        return false;
    };
    sale.add(u32::from(soup));
    sale.add(u32::from(fish));
    sale.book(till);
    true
}
```

Two lines more than the version with `?`, and they are the two lines that matter.

TPO, Chapter 25, solved a neighboring problem with **typestate**: an open file and a closed file
are two types, and only the open one has a `read`. Typestate says what you *may* do next.
Linearity says that you *must* do something. A protocol usually needs both, and they go together
well, since each step of a typestate consumes a value and returns another. In Rust the last step
is always optional.

### What Rust can do about it

There are three devices in Rust for values that must be used. You have seen the first two:

1. `#[must_use]` on a type warns if a value of this type is returned and ignored.
   `let _ = sell(5000);` and `drop(sell(5000));` are silent, and so is a value that is bound to a
   name and passed nowhere, except for the warning about the unused variable.
2. A destructor can repair, or write a log, or roll back.
3. A destructor can panic. This is called a drop bomb.

```rust
/// Panics if it is dropped.
struct Bomb;

impl Drop for Bomb {
    fn drop(&mut self) {
        panic!("this value must be used");
    }
}
```

The bomb goes off in the test that takes the wrong path. If no test does, it goes off at the
customer's. And `mem::forget` removes it without a sound. All three are worth using, and
Chapter 22 comes back to them. None of them is a guarantee.

It cannot be one, for a reason that is part of Rust's history. In 2015, shortly before version
1.0, somebody showed that safe code can keep a destructor from running, by putting a value into a
cycle of `Rc`s. An API for threads relied on its destructor for memory safety, and it had to go.
The decision was that leaking is safe, and `mem::forget` lost its `unsafe`. Since then no Rust
library may rely on the fact that a destructor runs. The Rust project has since accepted a goal
for 2026 and 2027 to let types opt out of being forgotten. How it will look is open.

## Containers and generic code

A vector of vouchers is as linear as a voucher. It cannot be dropped, since its destructor would
drop the elements. So how does a vector end?

```rattle
/// Voids all vouchers. An empty drawer may go.
#[unconfined]
pub fn clear(mut drawer: Vec<Voucher>) {
    while let Some(voucher) = drawer.pop() {
        println!("void: {}", void(voucher));
    }
    drawer.destroy_empty();
}
```

Rattle's `Vec` has a method `destroy_empty`, with the clause `requires { length self ≡ 0 }`. It is
a destructor with a precondition. Think about what this means. Rust's `drop` takes no arguments
and accepts everything. It can only do its best with whatever it finds. Here the compiler proves
that the drawer is empty when it goes. If you put a `break` into the loop, it is refused.

(The loop uses `while let` and not `for`, since a `for` loop drops its iterator, and an iterator
over vouchers could still hold some.)

The other thing that changes is the assignment. `*frame = new` would lose the old voucher. You
have to say what happens to it, and the usual way is to give it back:

```rattle
/// The new voucher goes into the frame, and the old one comes back.
#[total]
pub fn exchange(frame: &mut Voucher, new: Voucher) -> Voucher
    ensures { (frame.new ≡ new) × (result ≡ frame.old) }
{
    std::mem::replace(frame, new)
}
```

Rust programmers know `mem::replace` as the trick for moving something out from behind a `&mut`.
For linear types it is no trick but the normal form of an assignment.

Generic code has the largest change. A Rust function with a type parameter may silently drop a
`T`, and its signature does not say so. In Rattle it must say `T: Drop`, or it works for linear
types, too. So library authors have to decide for each function. Rattle's library has made the
decision for you in most cases. `Option::take`, `mem::swap` and `Vec::push` have no such bound.
`Vec::truncate` has to have one, and its contract even says what happens to the elements that are
cut off. `Drop` has a ghost member `dropped`, and `truncate` ensures it for each of them. So if
dropping something has a meaning for your type, this meaning can be stated and used, like that of
every other method.

It is instructive to go through a few signatures of the standard library with this question. Which
ones throw something away? `HashMap::insert` returns the old value, so it does not. `Option::or`
drops its second argument, if the first is a `Some`. `Vec::clear` drops everything. In Rust this
knowledge is in the documentation, if anywhere.

## What exactly once is worth

What have we gained, in a form that one can prove? Let us build a model in Lean. Programs are
lists of steps, vouchers have names, and a state has the vouchers that are held, the till, and the
sum of all sales:

```lean
/-- What a program can do with vouchers, which it calls by names. -/
inductive Step where
  | sell (name : String) (cents : Nat)
  | redeem (name : String)

structure State where
  held : List (String × Nat) := []
  till : Nat := 0
  sold : Nat := 0

/-- One step. A name that is not there, or not there any more, stops the program. -/
def Step.run (s : State) : Step → Option State
  | sell name cents =>
    some { s with held := (name, cents) :: s.held, sold := s.sold + cents }
  | redeem name => do
    let cents ← s.held.lookup name
    some { s with held := s.held.eraseP (name == ·.1), till := s.till + cents }

def run (s : State) : List Step → Option State
  | [] => some s
  | step :: rest => do run (← step.run s) rest
```

A program that uses a name twice stops with `none`. So a program that runs to its end has used
each voucher *at most* once. For *exactly* once, there must be none left in the end:

```lean
/-- No voucher is used twice. -/
def Affine (program : List Step) (last : State) : Prop := run {} program = some last

/-- No voucher is used twice, and none is left. -/
def Linear (program : List Step) (last : State) : Prop :=
  run {} program = some last ∧ last.held = []
```

One theorem holds for both, and it is a conservation law. What is held, plus what is in the till,
is what was sold. The proof goes through the steps:

```lean
def worth (held : List (String × Nat)) : Nat := (held.map (·.2)).sum

theorem worth_erase {held : List (String × Nat)} (found : held.lookup name = some cents) :
    worth (held.eraseP (name == ·.1)) + cents = worth held := by
  induction held with
  | nil => simp at found
  | cons first rest ih =>
    cases same : name == first.1 <;> simp [List.lookup, List.eraseP, same] at found ⊢
    · have := ih found
      simp only [worth, List.map_cons, List.sum_cons] at *
      omega
    · simp [worth, found, Nat.add_comm]

/-- What is held and what is in the till is what was sold. -/
theorem conserved {program : List Step} {s t : State} (ran : run s program = some t)
    (before : worth s.held + s.till = s.sold) : worth t.held + t.till = t.sold := by
  induction program generalizing s with
  | nil => simp_all [run]
  | cons step rest ih =>
    cases step with
    | sell name cents =>
      refine ih (s := _) ran ?_
      simp only [worth, List.map_cons, List.sum_cons] at *
      omega
    | redeem name =>
      cases found : s.held.lookup name with
      | none => simp [run, Step.run, found] at ran
      | some cents =>
        simp only [run, Step.run, found, Option.bind_eq_bind, Option.bind_some] at ran
        refine ih ran ?_
        have := worth_erase found
        simp only
        omega
```

And from it follow the two disciplines:

```lean
theorem affine_loses {program : List Step} (h : Affine program last) :
    last.till ≤ last.sold := by
  have := conserved h rfl
  omega

theorem linear_keeps {program : List Step} (h : Linear program last) :
    last.till = last.sold := by
  have := conserved h.1 rfl
  simpa [h.2, worth] using this
```

Compare the two conclusions. With "at most once" you get `≤`. No money is invented, and some may
be missing. With "exactly once" you get `=`. This is the whole difference between affine and
linear, in one character.

In our model someone has to *check* that `held` is empty in the end. In Rattle the type checker
does it, for every path through the program, before it runs. That is why linearity costs no proof.
What would otherwise be a global statement about the whole run, "every voucher that was sold has
been redeemed", becomes a local one that is checked function by function.

## What linearity does not promise

Now the fine print. This crate is verified:

```rattle
/// Takes a voucher and does nothing with it.
#[total]
pub fn lose(voucher: Voucher) {
    let mut slots: [Slot<Voucher>; 1] = slot::empty_array();
    slots[0].put(voucher);
}
```

```text
Verdict: the bytes of ch10_leak are verified.
nothing left
exit status 0
```

The voucher is gone, and nobody has redeemed it. A `Slot` is room for a value, which may be full
or empty, and nothing at run time knows which (Rattle's reference uses it to build containers).
Since it does not know whether there is a value, it cannot drop it, and a slot may go out of scope
with its content. The documentation says so, and it names two more places where safe code can
leave a linear value: a static, and a cycle of `Rc`s.

So the promise is: a linear value is **not lost silently**. It is not: every linear value is
consumed in the end. Someone who wants to lose a voucher can do it. Nobody will do it by accident,
since one does not put a voucher into a `Slot` by accident. Your contracts must not rely on more.
If the till's correctness depends on all vouchers being redeemed, this has to be in an `ensures`,
as it is in `evening`.

The library is careful here in one more place. Rust's `mem::forget` works for all types. In Rattle
it has the bound `T: Drop`, and the comment in the source explains: "It asks for `Drop`, so that
nobody loses a linear value by mistake." If you *really* want to lose a linear value, there is
`mem::forget_linear`, and it is `unsafe`.

### When the program dies

A second limit has to do with panics. In Rust a panic unwinds the stack and runs destructors on
the way. In Rattle a panic ends the process, and nothing runs. So a program that panics does not
redeem its vouchers, and neither does one that is killed or loses its power supply.

For the logic this is a simplification. After a panic there is no state about which anyone could
say anything. For you it means that cleaning up *outside* the process, a lock file or a
half-written order, must not depend on destructors or on linear values. In a server that has to
survive, a supervisor outside the process has to do it. This is true in Rust as well, and there it
is only easier to overlook.

A linear value also cannot live across an `await`, since a future can be dropped at such a point,
and the value with it. The compiler refuses it. It is a restriction, and it is the same mistake as
`?` in a different place.

## Why this default

Would it not be enough to have linear types as an option, `#[linear]`, for the few types that need
it? Two things speak against it.

The first is generic code. If "may be dropped" is what everybody assumes, then all generic code
assumes it, and a linear type cannot be put into anything. That is the trouble with adding it to
Rust now. There is a model for it: nearly every type is `Sized`, so that bound is the default, and
`?Sized` takes it away. A default bound for dropping would work in the same way. But the code that
already exists was written without the question.

The second reason is who writes the code. A default is what happens if nobody thinks about it. For
a type in Rust the answer to "what if this value is forgotten?" is "it is dropped". In Rattle
there is no answer until someone has given one. If a language model writes ten types and has not
thought about it, the compiler asks ten questions. For nine of them the answer is
`#[derive(Drop)]`, and it costs a line.

How often is it nine? We can count. The example programs that come with Rattle, among them a ray
tracer and a compiler for zlib data, have 106 structs and enums. 104 of them derive `Drop` or
`Copy`. The two that do not are in a small compiler. One is its type for expressions, and the
reason stands above it:

```rattle
/// It has no `Drop`, since a derived one would recurse. Use it up, or give it to `free`.
pub enum Expr {
```

A destructor that follows a deep tree by recursion can run out of stack. This is a known trap in
Rust, too, and there it springs when a value goes out of scope, in a line that is not there. The
authors of this compiler were not reminded of it by a crash. The type has no silent end, so they
had to write one.

### A language that needed it

Rattle is not the first language with this choice. **Move**, a language for programs that keep
digital coins, was made for the problem of our voucher. In Move, a struct may have up to four
*abilities*, and two of them are `copy` and `drop`. A struct without them can be neither
duplicated nor discarded, so all that one can do is to pass it on or to take it apart, and only
its module may do the latter. The Move Book has a name for a struct with no abilities at all: it
is a *hot potato*. Its typical use is the sale of this chapter. A function lends you something and
gives you a hot potato with it, and the only function that takes the potato off your hands is the
one that takes the loan back.

There, linearity was not a matter of taste. If code that nobody can take back handles money,
"forgotten" and "stolen" come to the same thing. Rattle's authors make the same choice for another
reason: code that nobody has read.

## Putting it together

How do you decide what a new type should be? Go through these questions in order:

| Question | If yes |
|---|---|
| Is it plain data, and is a copy as good as the original? | `#[derive(Clone, Copy)]` |
| If someone forgets it, is that always harmless? | `#[derive(Drop)]` |
| Is there exactly one right thing to do when it is forgotten, and can it be done without arguments and without failing? | `impl Drop` with a destructor |
| Else | say nothing: it is linear, and it needs a method that ends it |

Memory, for example, belongs to the third row. There is one right thing to do with it, and it
needs no decision. Files are a borderline case. Closing a file can fail, and Rust's `File` ignores
the error when it is dropped. Money, orders, locks that protect a protocol, answers to a request
that somebody waits for, and transactions belong to the last row.

The last row also tells you what the module needs: at least one public function that takes the
value and does not return it. Its contract is the place where you say what has to be true when
such a value ends. That is a sentence that a comment has rarely said clearly, and a type never.

## Common confusions

**"Linear means that there is only one reference to it."** This is what `&mut` guarantees. Linear
is about the owner and says that the value is not lost. You can lend a linear value as often as
you like.

**"Linear values are never leaked."** They are not lost by accident. A `Slot`, a static or a cycle
can hold one forever.

**"`Drop` means that a type has a destructor."** In Rattle it means that a value may go out of
scope. The destructor is optional.

**"`#[must_use]` is the same."** It is a warning about an ignored result. A value with a name that
is forgotten later, or a path through `?`, does not concern it.

**"A linear type needs proofs."** It needs none. The rule is a part of the type checker. The
proofs begin with the contract of the function that ends the value.

## Summary

- Contraction lets you use a value twice, and weakening lets you throw it away. Rust refuses the
  first unless a type is `Copy`. Rattle also refuses the second unless a type is `Drop`.
- In Rattle `Drop` is a permission. A type that says nothing is linear, and so is a type parameter
  without a bound.
- A linear value ends in a pattern that names all its fields. With private fields, only its module
  can do this, so the module decides what the end is.
- `?`, `return`, an assignment and the end of a scope are the places where values are lost. The
  compiler refuses each of them.
- At most once gives `≤`, exactly once gives `=`. The type system proves it function by function.
- Linear values are not lost silently, which is not the same as "never lost". `Slot`, statics,
  cycles and a dying process are the exceptions.

## Exercises

1. Write the five functions of "Five ways to lose it" in Rust and compile them. Which warnings do
   you get, and for which functions? Then add `#[must_use]` to `Voucher` and look again.
   *Hint:* a function parameter is not a result that somebody ignores.
2. Repair `overwrite` and `redeem_at` so that no voucher is lost, by changing only their result
   types and bodies.
   *Hint:* the caller can deal with what the function cannot. For `redeem_at`, `Option` has no
   room for what must go back, and `Result` has.
3. Add `#[derive(Drop)]` to the voucher of this chapter. Which contracts are still proved? Now
   delete the line that redeems `yours` in `evening`. Who notices? And who would notice if
   `evening` had no `ensures`?
   *Hint:* this shows what the contract does and what linearity does, one without the other.
4. A cash drawer must not stay open. Write `Drawer` with `open(&mut self) -> Key` and
   `close(&mut self, key: Key)`, so that a function that opens the drawer cannot be compiled
   without closing it.
   *Hint:* `Key` has no fields. The contracts speak about `self.old.open` and `self.new.open`.
5. Which bounds do these need: `first<T, U>` from above, `swap<T, U>(pair: (T, U)) -> (U, T)`, and
   `or<T>(it: Option<T>, otherwise: T) -> T`?
   *Hint:* for each path through the function, ask where every argument is at the end.
6. Add a step `split` to the Lean model, which replaces a voucher by two. Prove `conserved` again.
   *Hint:* give the first voucher `min first cents`, so that the step needs no condition. The new
   case of the proof is almost the one for `redeem`.
