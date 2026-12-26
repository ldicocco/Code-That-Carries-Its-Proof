<!-- verified: rattle 3237c14 -->
# Chapter 5 · Types That Mention Values

You already use types that mention values. `[u8; 32]` is one: the 32 is a number, it is
part of the type, and a function that wants a `[u8; 32]` refuses a `[u8; 31]` before the
program runs. Const generics let you write the number as a parameter. Then one day you try
to say something small, that joining an array of `N` elements with an array of `M` gives an
array of `N + M`, and Rust stops you.

It stops for a good reason. Once `N + M` may appear in a type, the compiler has to decide
whether `[u8; N + M]` and `[u8; M + N]` are the same type. They are, but that is a theorem
about addition, and a compiler that is asked to settle such questions needs a theory of
numbers. A language with dependent types accepts this consequence and makes it the main
feature. Types may contain any value, the equality of two types may need a proof, and you
may write that proof.

Every contract in this book is a type of this kind. So this chapter lays the foundation for
all that follow, and it does so in the order in which you might have invented the idea
yourself: from arrays that know their length to results that bring their evidence along.
TPO, Chapter 30 has the rules and the theory. Here we recall what they mean, and then ask a
practical question that it left aside: when should a property be *inside* a type, and when
should it stand *beside* the value?

**In this chapter you will learn:**

- what a type family is, and why a predicate is one
- how to read `(x : A) → B x` and `(x : A) × B x` in a contract
- why a contract is a type, and which way each half of it may be changed
- how an indexed type rules out bad values, what that costs, and what it does not notice
- why Rattle, and most verified code, uses plain types with facts beside them
- what is left of an index and of a proof when the program runs

## Where const generics end

Three guests, three shares. If both lists are arrays, the compiler can see to it that they
have the same length:

```rust
/// One share for each guest. The two arrays have the same length, or this is no call.
fn deal<const N: usize>(guests: [&str; N], shares: [u32; N]) -> [(&str, u32); N] {
    std::array::from_fn(|i| (guests[i], shares[i]))
}
```

`N` occurs three times, so `deal` cannot be called with three guests and two shares. No
check happens at run time, and no `Result` is returned, because there is nothing to report.
This is what one hopes for from a type.

Now two tables are pushed together:

```rust
fn join<T, const N: usize, const M: usize>(a: [T; N], b: [T; M]) -> [T; N + M] {
    let mut all = a.into_iter().chain(b);
    std::array::from_fn(|_| all.next().unwrap())
}
```

The body is fine. The signature is not:

```text
error: generic parameters may not be used in const operations
 --> compile_fail/ch05_concat.rs:4:73
  |
4 | fn join<T, const N: usize, const M: usize>(a: [T; N], b: [T; M]) -> [T; N + M] {
  |                                                                         ^ cannot perform const operation using `N`
  |
  = help: const parameters may only be used as standalone arguments here, i.e. `N`
```

A const parameter may be passed on, and that is all that may be done with it. The feature
that would lift the limit, `generic_const_exprs`, has been open since 2020 and was still
open when this chapter was written, as was the smaller design that is meant to come first
(rust-lang/rust, issues 76560 and 132980). The difficulty is the one from the opening. In
`join(a, b)` the compiler would have to compare types that contain arithmetic with unknown
numbers, and to say yes or no each time.

There is a second gap, and it matters more in practice. Where does `N` come from? From the
source code, always. The number of guests in a restaurant does not. Rust has a bridge for
this case, and it is worth a close look:

```rust
/// The length of a slice is a number at run time. `try_into` compares it, once, and from
/// then on it is in the type.
fn table_of_three(guests: &[&'static str]) -> Option<[&'static str; 3]> {
    guests.try_into().ok()
}
```

`try_into` compares a number at run time and then gives you a value whose *type* contains
the result of the comparison. Whoever holds the array need never compare again. Keep this
picture in mind. A dependent type system does the same, except that the 3 may be replaced by
a variable, and the comparison by any property whatsoever.

## A type for each value

A **type family** is a function that takes a value and returns a type. In Rust you may
think of `N ↦ [u32; N]`. In AnTT and Lean it is an ordinary function, and you can write one
down like any other:

```antt
abbrev pub Shares : ℕ → Type 0
Shares total = (shares : List ℕ) × (sum shares ≡ total)

abbrev Below : ℕ → Type 0
Below n = (i : ℕ) × (i < n)
```

`Shares 1000` is the type of the lists that add up to 1000, each with evidence that it
does. `Below 3` is the type of the indices into a table of three: a number, and evidence
that it is less than 3. (Lean's library calls it `Fin 3`.) Both are written with `abbrev`,
because a definition that is shut would hide from the checker that a `Below n` is a pair
(Chapter 4).

A family can also be a data type of its own, whose constructors decide which member of the
family they build. This is the vector that every introduction to dependent types begins
with, and ours is no exception:

```antt
pub data Vect (A : Type 0) : ℕ → Type 0 where
  nil : Vect A zero
  cons : {n : ℕ} → A → Vect A n → Vect A (suc n)
```

```lean
inductive Vect (α : Type) : Nat → Type where
  | nil : Vect α 0
  | cons {n : Nat} (head : α) (tail : Vect α n) : Vect α (n + 1)
```

The `A` to the left of the colon is a **parameter**: it is the same in both constructors.
The `ℕ` to the right is an **index**: `nil` builds a `Vect A zero`, and `cons` takes a
`Vect A n` to a `Vect A (suc n)`. There is no other way to build one, so a `Vect A 3` has
three elements. Nobody checks that. There is simply no other value.

> [!NOTE]
> This file uses the unary numbers of `std.Nat` and not the native ones that contracts use.
> The type checker has to compute with the indices, and native addition does not compute
> when one side is a variable (Chapter 4). This alone tells you something about the use of
> indices in programs that also have to be fast.

### A predicate is a family

You have met another kind of family in Chapter 3 without the name. `λ n. 0 < n` takes a
number to a type, the type of evidence that the number is positive. So does Chapter 1's
`Fair total guests`, which takes a list to the evidence that it is a fair split. A
**predicate** on `A` is a family over `A`, and the only thing that is special about it is
our interest in it: we ask whether the type has a value, and seldom which one.

This is the point where "types that mention lengths" turns into "types that state facts".
There is no border between the two. `Vect A 3` is a type for each length, `Fair 1000 3
shares` is a type for each list, and the machinery does not see a difference.

## For every value

If the type of a function's result mentions its argument, we have a **dependent function**.
You need two in order to see the point:

```antt
head : {A : Type 0} {n : ℕ} → Vect A (suc n) → A
head (cons first rest) = first
```

`head` has one clause. There is none for `nil`, and AnTT does not complain about a missing
case as it did in Chapter 3, because no `nil` has the type `Vect A (suc n)`: `zero` is not
the successor of anything. The type has excluded the case in which Rust's
`slice.first().unwrap()` panics, and the reader of the signature knows it.

The other example indexes a plain list:

```antt
at : {A : Type 0} → (xs : List A) → Below (length xs) → A
at [] (i, h) = absurd (omega h)
at (x ∷ xs) (zero, h) = x
at (x ∷ xs) (suc i, h) = at xs (i, omega h)
```

The second argument's type mentions the first argument's length. In the first clause the
list is empty, somebody claims to have an index into it, and `omega` finds the
contradiction: no `i` is less than 0. In the third the index is moved along by one, and its
evidence with it.

Compare what three languages make of `a[i]`:

| | What `a[i]` needs | Who provides it |
|---|---|---|
| Rust | nothing; the program compares `i` with the length and panics if it is too large | the machine, each time |
| Lean | evidence for `i < a.size`, an invisible argument | a tactic that tries the obvious, or you, with `a[i]'h` |
| Rattle | evidence for the same, a goal of the function that contains `a[i]` | a tactic, or a proof in `proofs/` |

Lean and Rattle do the same thing in different places. Lean's evidence is an argument of the
expression. Rattle's is a separate file, and the source line stays as it would be in Rust.
And with the evidence in hand, neither needs the comparison any more.

### Reading them aloud

`(x : A) → B x` is "for every `x` in `A`, a `B x`". Contracts consist of such sentences, so
it pays to read them fluently. Try this one before you go on. (`Mem m xs` says that `m` is
an element of `xs`.)

```antt
abbrev Riddle : Type 0
Riddle = (xs : List ℕ) → 0 < length xs
  → (m : ℕ) × Mem m xs × ((x : ℕ) → Mem x xs → x ≤ m)
```

Given a list, and evidence that it is not empty, we get a number, evidence that the number
is in the list, and a function that takes any element to evidence that it is not larger. In
fewer words, the largest element. Notice how each part does some work. Without `0 < length
xs` the type would be a false statement, since the empty list has no largest element, and
nobody could write the function. Without `Mem m xs` a cheat could return the sum. Without
the last part, the first element would do.

Rust's generic functions are the special case in which the argument is a type. The method
`first` of slices is a function of a type `T` first and of a slice second, and the type of
all that follows mentions `T`. What Rust does not have is the same thing with a value in the
place of `T`, except for the constants of the last section.

## There is a value

The other half of the vocabulary is the **dependent pair**, `(x : A) × B x`: a value,
together with something whose type mentions it. `Shares` and `Below` are two of them.

A pair is how a length that is only known at run time gets into a type. A program that reads
names from a file cannot return a `Vect Name 3`. It can return `(n : ℕ) × Vect Name n`, a
number and a vector of *that* length, and the caller learns `n` by looking at the first
component. In Rust this is just `Vec<T>`, whose length is a field, and `try_into` above
turned one into the other.

Much more often, the second component is not data. It is evidence. Here is Chapter 1's
splitter again, now as one function that returns a list and the proof about that list
together:

```antt
fair_split : (total guests : ℕ) → 0 < guests → (shares : List ℕ) × Fair total guests shares
fair_split total guests some = (split total guests, split_fair total guests some)
```

```lean
def fair_split (total guests : Nat) (some_guest : 0 < guests) :
    { shares : List Nat // Fair total guests shares } :=
  ⟨split total guests, split_fair total guests some_guest⟩
```

Read the AnTT signature aloud: for every total and every number of guests, given that there
is a guest, a list of shares that is a fair split of that total among those guests. Chapter
1 wrote the function and the theorem about it separately. Here the two are one, and we call
the result **certified**. In Lean the pair is a subtype, written `{ shares // … }`, and
`.val` takes the list out of it:

```lean
/-- info: [334, 333, 333] -/
#guard_msgs in
#eval (fair_split 1000 3 (by decide)).val
```

Note how the call has to supply the evidence for `0 < 3`, and how `by decide` computes it.

### A contract is a type

Look at the shape of `fair_split`: an argument, a condition on it, a result, and a condition
that relates the two. Every contract has it, so we can give it a name:

```antt
-- the programs that take an `x` with `Pre x` to a `y` with `Post x y`
abbrev pub Meets : (A B : Type 0) → (A → Type 0) → (A → B → Type 0) → Type 0
Meets A B Pre Post = (x : A) → Pre x → (y : B) × Post x y

fair_split' : Meets (ℕ × ℕ) (List ℕ) (λ bill. 0 < bill.1) (λ bill. Fair bill.0 bill.1)
fair_split' (total, guests) some = fair_split total guests some
```

`Meets A B Pre Post` is the type of the programs that take an `A` with the property `Pre`
to a `B` with the property `Post`. The splitter has such a type, if we make a pair of its two
arguments. You could write this down in Rust's syntax, with `requires` for `Pre` and
`ensures` for `Post`, and this is what Rattle does:

```rattle
fn split_into(total: u32, shares: &mut [u32])
    requires { 0 < length shares.old }
    ensures { Fair total (length shares.old) shares.new }
```

(This is a fragment. Chapter 16 writes and proves the whole function, and finds that a second
`requires` is needed.) Nothing here is new
except the notation. The clause after `requires` is the type of an argument that the caller
has to supply. The clause after `ensures` is the type of a second result, which the caller
receives. Neither exists at run time.

Once contracts are types, questions about contracts have answers that can be proved. For
instance, may you replace a contract by another one? The type says when:

```antt
weaken : {A B : Type 0} {Pre Pre' : A → Type 0} {Post Post' : A → B → Type 0}
  → ((x : A) → Pre' x → Pre x)
  → ((x : A) (y : B) → Post x y → Post' x y)
  → Meets A B Pre Post → Meets A B Pre' Post'
weaken enough implies f x ready =
  let (y, done) = f x (enough x ready) in (y, implies x y done)
```

You may ask for *more* before the call, as long as it is enough: `Pre'` has to imply `Pre`.
And you may promise *less* after it: `Post` has to imply `Post'`. The two arrows point in
opposite directions, and you know this from Rust, where a function that accepts any lifetime
fits where one for `'static` is wanted. It is variance, and TPO's Chapter 27 is about it.
The proof of `weaken` is a program that converts the evidence on the way in, makes the call,
and converts the evidence on the way out. A verifier does exactly this at each call.

This also says what an agent does when it "fixes" a proof by changing the contract. It
strengthens `requires` or weakens `ensures`, and `weaken` shows that the old program then
meets the new contract without any work. The direction that costs nothing is the direction
to watch.

### Evidence in the result, or a theorem beside the function

There are now two ways to say that the splitter is fair: the function `fair_split`, whose
result contains the evidence, and the pair of `split` and the theorem `split_fair`. Chapter
3's `choose` showed that you can pass from the first to the second. The other way, just
pack the two together, as `fair_split` does.

They carry the same information, and they feel different in use. The certified function
cannot be called without its evidence coming along. The plain function can be used by
programs that do not care, it runs without any packing, and a second theorem about it can be
added next year without a change to its type. Lean's library prefers the second style.
Rattle separates the two still further, and keeps the theorems about a function in another
folder.

## Inside the type or beside the value

So far everything has worked, and you may wonder why anyone would program without indices.
Here is the join that Rust refused:

```antt
unfoldable pub append : {A : Type 0} {m n : ℕ} → Vect A n → Vect A m → Vect A (m + n)
append nil ys = ys
append (cons x xs) ys = cons x (append xs ys)
```

The type is the wish from the beginning of this chapter, and the body is what you would
write for lists. But look at the order: `m + n`, the second length first. That is not a
matter of taste. In AnTT and in Lean, addition is defined by recursion on its right argument,
so `m + zero` computes to `m` and `m + suc n` to `suc (m + n)`. The two clauses need
precisely these two facts, and they get them for free, because the checker computes. With
`n + m` in the type, the first clause would need `zero + m ≡ m`, which is true, and which has
to be proved by induction.

So the *definition* of addition has leaked into the type of a function on vectors. One can
live with that. The next function shows where it leads.

### The first `n` guests move to the end

Two groups sit in a row, and they change places:

```antt
swap : {A : Type 0} {m n : ℕ} → Vect A n → Vect A m → Vect A (m + n)
swap front back = append back front
```

```text
ch05_swap.antt:8:19: TypeMismatch: in `swap`: expected type `Vect A (m + n)`, but this has type `Vect A (n + m)`
  computed as far as they go, the two types are `Vect A (m + n)` (expected) and `Vect A (n + m)` (found)
  `A`, `m`, `n` are not in scope here, so what is shown does not paste back as it stands; those that their clause passes over on the left, as `_` or implicit arguments, name there first: `{name = …}`
  `m + n` computes no further: `◌+◌` matches on `n`
```

There are as many guests as before. The checker sees two types that both compute no
further and are not alike, and stops, as Rust did with `N + M`. The difference is that now we
can do something about it. We have a proof that `n + m ≡ m + n`, and `subst` moves a value
along such an equation from one member of a family to another:

```antt
-- the first `n` guests go to the end of the table
swap : {A : Type 0} {m n : ℕ} → Vect A n → Vect A m → Vect A (m + n)
swap {A} {m} {n} front back = subst (Vect A) (add_comm n m) (append back front)
```

In Lean the same move is written with a triangle:

```lean
/-- The first `n` guests go to the end of the table. -/
def swap {α : Type} {m n : Nat} (front : Vect α n) (back : Vect α m) : Vect α (m + n) :=
  Nat.add_comm n m ▸ append back front
```

This is honest work, and it is not finished. Suppose that you want to prove that `swap` puts
the right people in the right places. The statement is about the elements, and between you
and the elements stands a `▸`. You have to prove first that moving a vector along an equation
does not change what is in it:

```lean
theorem toList_append {α : Type} {m n : Nat} (xs : Vect α n) (ys : Vect α m) :
    (append xs ys).toList = xs.toList ++ ys.toList := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [append, toList, ih]

theorem toList_cast {α : Type} {m n : Nat} (same : m = n) (v : Vect α m) :
    (same ▸ v : Vect α n).toList = v.toList := by
  subst same; rfl

theorem swap_right {α : Type} {m n : Nat} (front : Vect α n) (back : Vect α m) :
    (swap front back).toList = back.toList ++ front.toList := by
  rw [swap, toList_cast, toList_append]
```

None of these three theorems is hard. But two of them exist only because of the index. With a
plain list, `swap front back` is `back ++ front`, there is nothing to move, and there is
nothing to prove about its elements, since the definition says it all. What about the length?
It is a fact beside the value, and it takes a line on the day when somebody asks for it:

```antt
swap_length : {A : Type 0} → (front back : List A)
  → length (back ++ front) ≡ length (front ++ back)
swap_length front back = omega (length-append)
```

### What the index did not notice

There is a more serious objection. Why did we have to prove that `swap` is right? Its type
is precise, and the checker accepted it. Here is another function that it accepts, with the
same type, and without any `subst`:

```antt
-- has the type of `swap`, and leaves everybody where they are
stay : {A : Type 0} {m n : ℕ} → Vect A n → Vect A m → Vect A (m + n)
stay front back = append front back
```

Everybody stays where they are. The type speaks about the number of guests, and `stay` keeps
the number. An index records one aspect of a value, chosen on the day when the type was
declared, and it is silent about all others. That is the same trap as the test suite in
Chapter 1, in better clothes. A type that is precise about the wrong thing gives you more
confidence than it has earned.

### When to use which

You now have two ways to say "a list of `n` shares":

| | Index: `Vect ℕ n` | Beside: `(xs : List ℕ) × (length xs ≡ n)` |
|---|---|---|
| Bad values | cannot be built | cannot be certified |
| Functions on lists | have to be written again | all still work |
| Fits when | the index follows the shape of the data | the property is discovered along the way |
| The price | equations inside types | a proof at each step |
| A new property | is a new type | is a new line |

The index wins where the shape of the data and the property are one and the same. TPO's
well-typed terms were such a case, and so are the dimensions of a matrix and the states of a
protocol. There the checker does the proof while it checks the program, and you never
notice.

For programs that were not written around one property, the second column wins, and it is the
one that Rattle chose. In a contract a `Vec` is an ordinary list. Its length is
`length self.now`, a number like any other, and what a function needs to know about it stands
in a clause. This is the contract of indexing, from a vector in Rattle's own tests:

```rattle
#[total]
pub fn at(&self, index: usize) -> &T
    requires { index < length self.now }
    ensures { specs.IsAt self.now index result.now }
```

`requires` has the evidence that `Below` had, and it stands beside an ordinary `usize`. The
callers of this function are ordinary code. No type of theirs has to change when tomorrow's
contract needs to know that the list is also sorted.

## What is left at run time

A proof may be a thousand times larger than the program. Whether you can afford it depends on
whether it is still there when the program runs.

**In Rust** the length of an array lives in the type only. The program prints it:

```text
&[u32; 3] takes 8 bytes, &[u32] takes 16
```

A reference to a `[u32; 3]` is an address. A reference to a slice is an address and a length,
because nobody knows the length otherwise. The type is precise in one case and the value is
larger in the other.

**In Lean** it depends on what the thing is. Proofs, the members of `Prop`, are erased, and a
subtype such as the result of `fair_split` is represented by the list alone. An index is not a
proof. The `n` in `cons {n : Nat}` is data, and the braces only mean that you do not have to
write it. So each cell of our vector stores a number, and a program can read it:

```lean
/-- Reads the length off the first element, without a walk to the end. -/
def size {α : Type} {n : Nat} : Vect α n → Nat
  | nil => 0
  | cons (n := rest) _ _ => rest + 1

/-- info: 3 -/
#guard_msgs in
#eval (cons 'a' (cons 'b' (cons 'c' nil))).size
```

A function that knows the length without walking the list has to have it from somewhere.
Lean's own `Vector` avoids this. It is an array with a proof that its size is `n`, so it is
built in the second style of the last section, and its proof is erased.

**In AnTT** the question does not arise, because AnTT's terms are not part of your program.
There is no `Prop` to mark what may be erased, and none is needed. **Rattle** draws the line
in the syntax: what stands in a clause or in a `ghost` field, and all of `specs/` and
`proofs/`, is for the checker, and everything else is compiled. You can see at a glance which
is which.

## Putting it together: a line for each guest

The certified style shows its strength when certified functions call each other. Our till
should not print three amounts. It should print a bill, with a name on each line, and the
lines should add up. We already have the shares. What remains is to deal them out:

```antt
-- one line for each guest, as long as there are shares
unfoldable deal : {Name : Type 0} → List Name → List ℕ → List (Name × ℕ)
deal (name ∷ names) (share ∷ shares) = (name, share) ∷ deal names shares
deal _ _ = []

unfoldable pub owed : {Name : Type 0} → List (Name × ℕ) → ℕ
owed [] = 0
owed (line ∷ lines) = line.1 + owed lines

owed_deal : {Name : Type 0} → (names : List Name) (shares : List ℕ)
  → length shares ≡ length names → owed (deal names shares) ≡ sum shares
unfolding deal owed sum
owed_deal [] [] same = omega
owed_deal [] (share ∷ shares) same = absurd (omega same)
owed_deal (name ∷ names) [] same = absurd (omega same)
owed_deal (name ∷ names) (share ∷ shares) same = omega (owed_deal names shares (omega same))

pub bill : {Name : Type 0} → (total : ℕ) (names : List Name) → 0 < length names
  → (lines : List (Name × ℕ)) × (owed lines ≡ total)
bill total names some =
  let (shares, fair) = fair_split total (length names) some in
  (deal names shares, owed_deal names shares fair.count ∙ fair.exact)
```

Follow the evidence through the last definition, from the call of `fair_split` to the result.

1. `fair_split` wants evidence that there is a guest. We have it: it is our own argument
   `some`, handed on. The caller owes it to us, and we owe it to the function that we call.
2. It returns `shares` and `fair`, a record with the three facts from Chapter 1.
3. `deal` pairs names with shares and stops when either runs out. That is a danger. If there
   were fewer names than shares, money would be lost without a sound, the kind of bug that a
   `zip` hides in every language.
4. `owed_deal` says that no money is lost *if* the lengths agree. `fair.count` is evidence
   that they do.
5. `fair.exact` says that the shares add up to the total. `∙` chains the two equations: what
   the lines owe is the sum of the shares, and that is the total.

Look at the proof of `owed_deal` as well. Its two middle clauses are the cases in which one
list is longer. In both, `same` claims that a positive number equals 0, `omega` turns the claim
into a contradiction, and `absurd` closes the case. The dangerous situation in step 3 has not
been avoided by care. It has been considered, and shown not to arise.

Each function received what it needed and passed on what the next one needed, and no function
looked into another's body. `bill` knows nothing about quotients and remainders. If you replace
`split` by a version that favors the last guests, `bill` does not change, and neither does its
proof. This is modular reasoning, and it is what makes contracts scale.

In Lean the program has the same parts, and a subtype for the result:

```lean
theorem sum_zip (names : List String) (shares : List Nat)
    (same : shares.length = names.length) :
    ((names.zip shares).map Prod.snd).sum = shares.sum := by
  rw [List.map_snd_zip (by omega)]

/-- One line for each guest, and evidence that the lines add up to the total. -/
def bill (total : Nat) (names : List String) (some_guest : 0 < names.length) :
    { lines : List (String × Nat) // (lines.map Prod.snd).sum = total } :=
  let ⟨shares, fair⟩ := fair_split total names.length some_guest
  ⟨names.zip shares, by rw [sum_zip names shares fair.count, fair.exact]⟩

/-- info: [("Ada", 334), ("Kurt", 333), ("Per", 333)] -/
#guard_msgs in
#eval (bill 1000 ["Ada", "Kurt", "Per"] (by decide)).val
```

It runs, and what it prints is a list of pairs. The evidence has done its work before.

## Common confusions

**"Dependent types are computed at run time."** The value that a type mentions may be known at
run time only, as the number of guests is. The *checking* is finished before the program
starts, and it covers every value that the variable can take. A function on `Vect A n` has been
checked once, for all `n`.

**"`(n : ℕ) × Vect A n` says that there is a vector for every `n`."** That would be
`(n : ℕ) → Vect A n`. The pair holds one number and one vector. The function promises a vector
for whichever number you name, and for `A = ⊥` it cannot be written, although the pair can: take
`n = 0`.

**"The type of `swap` proves that it swaps."** It proves that the lengths are right. `stay` has
the same type. Ask of every precise type which wrong programs it still admits.

**"If two types are obviously equal, the checker will see it."** It sees what computing shows. For
everything else it wants an equation, and it wants to be told where to use it. Chapter 6 is about
the difference.

**"A subtype in Lean and a pair in AnTT are the same."** They carry the same information. In Lean,
two elements of a subtype are equal as soon as their values are, since proofs do not count. In
AnTT you need to know that the second component is a mere proposition (Chapter 3), which it
usually is.

## Summary

- A type family is a function from values to types. Vectors of a length, indices below a bound
  and predicates are all families.
- `(x : A) → B x` is "for every `x`", and `(x : A) × B x` is "there is an `x`", with the `x` in
  hand.
- A contract is the type `(x : A) → Pre x → (y : B) × Post x y`. `requires` and `ensures` are
  another notation for its two conditions.
- One may strengthen what a contract requires and weaken what it ensures without touching the
  program. In review, look at changes in that direction first.
- An index inside a type makes bad values impossible to build. It also puts equations into types,
  and it is silent about everything that it does not mention.
- A fact beside a plain value costs a proof at each step and leaves the types alone. Rattle's
  contracts work in this way.
- Proofs are not there at run time. Indices may be, in Lean, unless the type is designed to avoid
  it.

## Exercises

1. Write this function in Rust. Name one mistake in the body that the signature excludes and
   one that it does not.

   ```rust
   fn transpose<const R: usize, const C: usize>(rows: [[u32; C]; R]) -> [[u32; R]; C]
   ```

   *Hint:* `std::array::from_fn` twice. For the second part, think of an input with `R == C`.
2. Define `tail`, `zip` and `last` for `Vect` in AnTT. `last` returns the last element, and
   has the type that `head` has. How many clauses does each of them need?
   *Hint:* `last` has to look at two cells. For `zip`, write only the clauses that you think are
   needed, and see whether AnTT agrees.
3. Take away one of the two conditions in `Riddle`'s result, and describe the simplest useless
   function that has the type that is left. Do the same for the other condition. Then take away
   the hypothesis `0 < length xs` instead. What changes?
   *Hint:* for the hypothesis, ask what the function should do with `[]`. You are looking for a
   reason why no function exists.
4. Contracts can be chained. Write a function with this type. Which information about the
   result does the type lose?

   ```antt
   Meets A B P (λ _. Q) → Meets B C Q (λ _. R) → Meets A C P (λ _. R)
   ```

   *Hint:* the body is one `let` and one call. For the question, look at what the `λ _` ignore.
5. Strengthen the result type of `swap` so that `stay` no longer has it. Keep `Vect`, and use a
   function `to_list` that you write yourself.
   *Hint:* return a pair, and prove first that `to_list` takes `append` to `++`. In `swap` you can
   then move the whole pair with one `subst`, along a family that you write as a `λ`.
6. `bill` requires a guest. Write `bill?`, which requires nothing and returns either lines that
   add up or evidence that `names ≡ []`.
   *Hint:* two clauses. Which of the two styles would you offer to a colleague, and why?
