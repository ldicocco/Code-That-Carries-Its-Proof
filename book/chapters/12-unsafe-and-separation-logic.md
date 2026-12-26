<!-- verified: rattle 3237c14 -->
# Chapter 12 · Unsafe Code and Separation Logic

Until now this book has hardly mentioned memory, and that was the borrow checker's doing. While
you hold a `&mut`, nobody else can look. So a proof may pretend that a vector is a list, and that
pushing to it makes a new list. In every chapter so far, the proofs were about values, and the
places where the values live did not come up.

Raw pointers take this away. Two of them may point to the same byte. Writing through one changes
what the other reads, and no type says so. This is what `unsafe` is for: it marks the places where
you know something about memory that the compiler does not. If such a block is to be proved and
not trusted, the proof needs a language in which that knowledge can be written down.

One could describe memory as a large table from addresses to values. It has been tried. Every
statement then needs a clause for all that did *not* change: writing here leaves that address
alone, and that one, and all the others. Separation logic, which Peter O'Hearn, John Reynolds,
Hongseok Yang and others developed around 2001, removed those clauses with one new connective. It
is read "and", and it means "and elsewhere". TPO, Chapter 32, has built a small separation logic
in order to say what Rust's types mean. Here we need it for another purpose: to walk through a
program, statement by statement, and to keep account of what we own. That is what a proof about
`unsafe` code does in Rattle, and by the end of the chapter you will have read one.

**In this chapter you will learn:**

- why the ordinary "and" is the wrong word for facts about memory
- how to read `points`, `∗` and `⊢`, and which rules they follow
- the frame rule, the reason that a proof about a function stays small
- how to prove a program with pointers by walking through it
- why any share of a place is enough to read, and only the whole to write
- how to read one of Rattle's proofs by hand, step by step, without writing one
- how a safe interface hides all of this

## Two pointers and one place

Here is a function that writes through two pointers and reads through the first:

```rust
/// Writes through both pointers, and reads through the first.
///
/// # Safety
///
/// Both pointers must be valid for reads and writes. They may be equal.
unsafe fn write_both(p: *mut u8, q: *mut u8) -> u8 {
    // SAFETY: the caller promises that both are valid.
    unsafe {
        *p = 1;
        *q = 2;
        *p
    }
}

fn main() {
    let (mut soup, mut cake) = (0, 0);
    let (p, q) = (&raw mut soup, &raw mut cake);
    // SAFETY: both point to live variables of this function.
    let (apart, same) = unsafe { (write_both(p, q), write_both(p, p)) };
    println!("two places: {apart}, one place: {same}");
}
```

```text
two places: 1, one place: 2
```

The program is correct Rust. It has no undefined behavior, for raw pointers may be equal. But what
is the contract of `write_both`? You would like to say that it returns 1. It does, unless `p` and
`q` are the same place.

With `&mut` the question does not arise. The same function on two `&mut u8` always returns 1, and
the call that could spoil it is refused:

```text
error[E0499]: cannot borrow `soup` as mutable more than once at a time
  --> compile_fail/ch12_alias.rs:12:42
   |
12 |     println!("{}", write_both(&mut soup, &mut soup));
   |                    ---------- ---------  ^^^^^^^^^ second mutable borrow occurs here
   |                    |          |
   |                    |          first mutable borrow occurs here
   |                    first borrow later used by call
```

So the type `&mut` carries a piece of knowledge, "this place, and nobody else has it", and a raw
pointer has lost it. We have to put it back by hand.

The obvious attempt is a precondition such as "`*p` is a valid place, `*q` is a valid place, and
`p ≠ q`". For two pointers that is good enough. For ten pointers you need 45 inequalities, and for
a list whose nodes lie scattered over the heap you cannot even write them down, because you do not
know how many there are. Worse, the contract says nothing about the rest of the memory. A caller
who keeps a third pointer `r` learns nothing about `*r` after the call. You would have to promise
that all other places are unchanged, in this contract and in every other.

Both problems have the same cause. The statement "`*p` is 1" is about the whole world, seen from
one place. What we want is a statement about a *part* of the world, and a way to say that two
parts have nothing in common.

## A logic of owning

Read `p ↦ 1` as "**I own the place at `p`, and it holds 1**". This is a statement about a piece of
memory that belongs to somebody, and not about memory in general. Our Lean version is called
`points`, and says one thing more, the share that I own, which will become important later. For
the moment it is always the whole.

Read `P ∗ Q` as "**I own what `P` describes, and separately what `Q` describes**". The star is
called the separating conjunction. It demands that what I own can be cut into two pieces, one for
each side.

With this reading, `p ↦ 1 ∗ q ↦ 2` says everything that was missing. There are two places, and
they are different, since the same place cannot be in both pieces. For ten pointers you write ten
terms and nine stars.

The "I" in these sentences is whoever is at work at the moment, a function or a thread.

Last, read `P ⊢ Q` as "**whoever owns `P` can trade it for `Q`**". Nothing happens in memory
during such a trade. It is a change in how we describe our property.

Try a few rules, and you will see that they are the rules of property and not of truth:

- `P ∗ Q ⊢ Q ∗ P`. The order in which I list my things does not matter.
- Not `P ⊢ P ∗ P`. Owning a place does not make me the owner of two. For ordinary statements the
  same is harmless: if it rains, then it rains and it rains.
- `P ∗ Q ⊢ P`, throwing a part away, is a matter of taste. In some versions of the logic it holds,
  and a proof may forget what it owns. In others it does not, and whoever owns memory must account
  for it in the end.

The second and third are the two structural rules of Chapter 10, contraction and weakening. A
logic without the first is what TPO's Part V calls substructural. That is why the logic and Rust's
ownership fit together so well. The same idea was applied once to variables and once to memory.

## The logic in Lean

Definitions make this precise, and there are only a few. The file `Ch12/Separation.lean` has all
of them, with the proofs, in about 270 lines of plain Lean. If you know the version of TPO,
Chapter 32, look out for two differences: there are shares, and the frame is a part of the
definition of a triple.

### Owned memory

What somebody owns is a part of some places. We count the parts of one place in quarters:

```lean
/-- A share of a place, in quarters, and the value that the place holds. -/
structure Part where
  quarters : Nat
  value : Nat

abbrev whole : Nat := 4

/-- What somebody owns: a part of some places, and nothing of the others. -/
abbrev Owned := Nat → Option Part

def nothing : Owned := fun _ => none

def only (place : Nat) (part : Part) : Owned :=
  fun p => if p = place then some part else none
```

Property of two owners can lie side by side, and it can be put together:

```lean
/-- Two parts of one place can belong to two owners if they agree about the value, and if
together they are no more than the whole. -/
def Compatible : Option Part → Option Part → Prop
  | some a, some b =>
    a.value = b.value ∧ 0 < a.quarters ∧ 0 < b.quarters ∧ a.quarters + b.quarters ≤ whole
  | _, _ => True

def joinParts : Option Part → Option Part → Option Part
  | some a, some b => some ⟨a.quarters + b.quarters, a.value⟩
  | some a, none => some a
  | none, b => b

def Beside (mine yours : Owned) : Prop := ∀ p, Compatible (mine p) (yours p)

def join (mine yours : Owned) : Owned := fun p => joinParts (mine p) (yours p)
```

Read `Compatible` as the law of this small world. If two people both own a part of a place, they
see the same value there, and together they have no more than four quarters. If one of them has
all four, then the other has nothing.

An assertion is a condition on what I own:

```lean
abbrev Assertion := Owned → Prop

/-- I own this share of the place, and the place holds this value. -/
def points (quarters place value : Nat) : Assertion :=
  fun mine => 0 < quarters ∧ mine = only place ⟨quarters, value⟩

/-- Both, and separately. -/
def sep (P Q : Assertion) : Assertion :=
  fun mine => ∃ a b, Beside a b ∧ mine = join a b ∧ P a ∧ Q b

/-- A fact, which owns nothing. -/
def fact (φ : Prop) : Assertion := fun mine => φ ∧ mine = nothing

/-- Whoever owns `P` can trade it for `Q`. -/
def Entails (P Q : Assertion) : Prop := ∀ mine, P mine → Q mine
```

`sep` is the star. Its definition says what we said in words: my property can be cut into `a` and
`b`, which lie side by side, and one meets `P` and the other `Q`. (In the listings, `⊢ₛ` stands
for `Entails`, so that it does not collide with Lean's own turnstile.) That a place cannot be
owned twice is now a theorem, and so is the inequality that we did not want to write:

```lean
theorem not_twice (place v w : Nat) (mine : Owned) :
    ¬ (points whole place v ∗ points whole place w) mine := by
  rintro ⟨a, b, beside, _, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
  have := beside place
  simp [Compatible, only, whole] at this

theorem different (p q v w : Nat) (mine : Owned)
    (h : (points whole p v ∗ points whole q w) mine) : p ≠ q := by
  rintro rfl
  exact not_twice p v w mine h
```

### Programs and what is proved of them

A program is what remains to be done: return a result, or load from a place, or store to one, and
then go on.

```lean
/-- What remains to be done. A place that does not exist cannot be used. -/
inductive Program where
  | done (result : Nat)
  | load (place : Nat) (next : Nat → Program)
  | store (place value : Nat) (next : Program)

abbrev Memory := Nat → Option Nat

def Program.run : Program → Memory → Option (Nat × Memory)
  | done result, memory => some (result, memory)
  | load place next, memory =>
    match memory place with
    | some value => (next value).run memory
    | none => none
  | store place value next, memory =>
    match memory place with
    | some _ => next.run fun p => if p = place then some value else memory p
    | none => none
```

It runs on ordinary memory, which knows nothing of owners. A place that does not exist stops the
program, and `run` returns `none`. This stands for undefined behavior.

And now the statement that connects a program with what is owned before and after it:

```lean
/-- The memory is as the owners say. -/
def Describes (all : Owned) (memory : Memory) : Prop :=
  ∀ place part, all place = some part → memory place = some part.value

/-- Whoever owns `P` can run the program, and owns `Q` of the result afterwards. `rest` is
what others own at the same time, whoever they are. -/
def Triple (P : Assertion) (program : Program) (Q : Nat → Assertion) : Prop :=
  ∀ mine rest memory, P mine → Beside mine rest → Describes (join mine rest) memory →
    ∃ result after mine', program.run memory = some (result, after)
      ∧ Q result mine' ∧ Beside mine' rest ∧ Describes (join mine' rest) after
```

This is called a **triple**, after Tony Hoare. `P` is the precondition, `Q` is the postcondition,
which may mention the result, and the program stands between them. Take your time with the
definition, because three promises are packed into it. The program does not get stuck. Afterward I
own something that meets `Q`. And whatever others owned, `rest`, still describes the memory
afterward, so nobody else has been disturbed.

The last promise is the remarkable one. `rest` comes after "for all", so the triple holds in *any*
company.

### The frame rule

From this follows the rule for which separation logic is famous:

```lean
theorem frame {P : Assertion} {program : Program} {Q : Nat → Assertion} (R : Assertion)
    (proved : Triple P program Q) :
    Triple (P ∗ R) program (fun result => Q result ∗ R) := by
  rintro _ rest memory ⟨mine, framed, apart, rfl, p, r⟩ beside describes
  have ⟨apart', beside'⟩ := beside_assoc.mp ⟨apart, beside⟩
  rw [join_assoc] at describes
  have ⟨result, after, mine', ran, q, next_to, now⟩ :=
    proved mine (join framed rest) memory p beside' describes
  have ⟨next_to', beside''⟩ := beside_assoc.mpr ⟨apart', next_to⟩
  exact ⟨result, after, join mine' framed, ran, ⟨mine', framed, next_to', rfl, q, r⟩,
    beside'', by rwa [join_assoc]⟩
```

If a program turns `P` into `Q`, then it also turns `P ∗ R` into `Q ∗ R`, for every `R`. The proof
moves `R` from my side to the side of the others, uses what was proved, and moves it back. All
that it needs is that property can be regrouped.

![The frame rule: a proof mentions what its program uses, and everything else is carried past.](../images/ch12-frame.svg)

This is the promise about "all the others" which we could not write into the contract. We do not
have to. A contract mentions the places that the function uses. Everything that it does not
mention stays as it is, and the caller may rely on it. Rust programmers know the effect from
another side. If you call `f(&mut a)`, you know that `b` has not changed, and you know it from the
signature.

The rule makes proofs *local*. A function with three pointers has a proof about three places, in a
program with a million of them. O'Hearn, Reynolds and Yang gave their paper of 2001 the title
"Local Reasoning about Programs that Alter Data Structures".

## Walking through a program

To prove a triple, one could unfold its definition each time. Nobody wants to do that. We prove
one rule for each kind of statement, and then a proof is a walk through the program from its first
line to its last.

Here are three of them. Read each as advice: to prove the triple at the bottom, prove the one in
`rest_of`.

```lean
theorem trading {P P' : Assertion} {program : Program} {Q : Nat → Assertion}
    (trade : P ⊢ₛ P') (rest_of : Triple P' program Q) : Triple P program Q :=
  fun mine rest memory p => rest_of mine rest memory (trade mine p)

theorem returning {P : Assertion} {Q : Nat → Assertion} {result : Nat}
    (trade : P ⊢ₛ Q result) : Triple P (.done result) Q :=
  fun mine _ memory p beside describes =>
    ⟨result, memory, mine, rfl, trade mine p, beside, describes⟩

/-- Any share of a place can be read. -/
theorem loading {R : Assertion} {quarters place value : Nat} {next : Nat → Program}
    {Q : Nat → Assertion}
    (rest_of : Triple (points quarters place value ∗ R) (next value) Q) :
    Triple (points quarters place value ∗ R) (.load place next) Q := by
```

`trading` changes how the property is described, and does not touch the program. `returning` ends
a walk. `loading` steps over a load, and the rest of the program then knows the value. The fourth
is for a store:

```lean
/-- Only the whole of a place can be written. -/
theorem storing {R : Assertion} {place old new : Nat} {next : Program} {Q : Nat → Assertion}
    (rest_of : Triple (points whole place new ∗ R) next Q) :
    Triple (points whole place old ∗ R) (.store place new next) Q := by
```

Before the store, the place holds `old`, and afterward `new`. `R` is all that I own besides, and
nothing happens to it.

### Two stores and a load

Now `write_both`, in our small language:

```lean
/-- `*p = 1; *q = 2; *p` -/
def writeBoth (p q : Nat) : Program :=
  store p 1 (store q 2 (load p done))

def result (program : Program) (memory : Memory) : Option Nat :=
  (program.run memory).map (·.1)

example : result (writeBoth 5 6) (fun _ => some 0) = some 1 := by decide
example : result (writeBoth 5 5) (fun _ => some 0) = some 2 := by decide
```

The two runs show the same as the Rust program. The theorem is about all places and all old
values:

```lean
theorem writeBoth_gives_one (p q a b : Nat) :
    Triple (points whole p a ∗ points whole q b) (writeBoth p q)
      fun result => (points whole p 1 ∗ points whole q 2) ∗ fact (result = 1) := by
  apply storing                             -- *p = 1
  apply trading comm                        -- q to the front
  apply storing                             -- *q = 2
  apply trading comm                        -- p to the front
  apply loading                             -- *p
  exact returning (add_fact rfl)
```

Go through it with a finger on the program. The account starts as `p ↦ a ∗ q ↦ b`. The first store
changes the entry for `p`. The rules look at the front of the account only, so `comm` brings `q`
to the front, and the second store changes that entry. Another `comm`, and the load finds `p ↦ 1`,
for nothing has touched it since. The result is 1.

At no point did we show that `p` and `q` are different. It is in the star. And it cannot be
avoided: for two equal pointers there is no way to begin, since nobody can own `p ↦ a ∗ p ↦ b`.

Is the theorem then useless for a caller whose two pointers are equal? It is, and this is right.
That caller gets another result, 2, and needs another theorem (Exercise 2). A contract that
promised something for both cases would have to say "1 or 2".

### Seven

The next program is even smaller. We need it because Rattle's documentation has the same one, and
soon we shall read that proof:

```lean
/-- `*start = 7; *start` -/
def byte (start : Nat) : Program :=
  store start 7 (load start done)

theorem byte_gives_seven (start old : Nat) :
    Triple (points whole start old) (byte start)
      fun result => points whole start 7 ∗ fact (result = 7) := by
  apply trading (add_fact trivial)          -- something to stand beside it: nothing
  apply storing
  apply loading
  exact returning (mono itself fun _ here => ⟨rfl, here.2⟩)
```

A technical remark: `storing` expects something beside the place, and here there is nothing. So
the first step adds a fact that owns nothing.

## Shares

Let us look at a program that only reads:

```lean
/-- `*p + *q`, which only reads. -/
def readBoth (p q : Nat) : Program :=
  load p fun a => load q fun b => done (a + b)

theorem readBoth_adds (p q a b : Nat) :
    Triple (points 1 p a ∗ points 1 q b) (readBoth p q)
      fun result => (points 1 q b ∗ points 1 p a) ∗ fact (result = a + b) := by
  apply loading
  apply trading comm
  apply loading
  exact returning (add_fact rfl)

/-- Twice the same place: one quarter for each pointer. -/
theorem readBoth_same (p a : Nat) :
    Triple (points 2 p a) (readBoth p p)
      fun result => (points 1 p a ∗ points 1 p a) ∗ fact (result = a + a) :=
  trading (split_share 1 1 p a (by decide) (by decide) (by decide)) (readBoth_adds p p a a)
```

Its first theorem asks for one quarter of each place, and that is enough, because `loading` works
with any share. The second one is about `p` and `p`. Two pointers to the same place were a problem
as long as one of them could write. If both only read, there is no reason to forbid it, and shares
allow it. I cut my share into two:

```lean
theorem split_share (q r place v : Nat) (hq : 0 < q) (hr : 0 < r) (le : q + r ≤ whole) :
    points (q + r) place v ⊢ₛ points q place v ∗ points r place v := by
```

Each pointer gets one of the pieces. `*p + *p` is proved by the theorem about `*p + *q`.

This is the rule about references in Rust, as arithmetic. A `&mut` is the whole, and there can be
only one. A `&` is a share, and there can be many, but as long as one of them is out, nobody has
the whole, and so nobody can write. "Many readers or one writer" does not have to be stated. It
follows from 4 + 1 being more than 4.

John Boyland introduced the idea in 2003, for a type system, and it soon went into separation
logic. He used fractions, which can always be cut once more. Rattle has the same with less
arithmetic: a share is the whole, or half of another share. With our quarters the fifth reader has
to wait outside.

## A proof by hand, read closely

Now to Rattle. Safe code is proved by the compiler and by the tactics that you have met. Code that
follows a raw pointer is different. In the words of the documentation, it "is proved by hand in
separation logic". The guide to this, `rattle/docs/BY_HAND.md`, opens with a program that writes a
byte through one pointer and reads it through another (Apache 2.0, like all fragments of this
section):

```rattle
fn main() -> u8
    ensures { result ≡ 7 }
{
    let mut byte: u8 = 0;
    let start = &raw mut byte;
    unsafe {
        let address = addr(start);
        store(with_addr(start, address), 7);
        load(start)
    }
}
```

`addr` turns a pointer into a number, and `with_addr` makes a pointer of a number again. `store`
and `load` are what `*p = 7` and `*p` become. The program is one of the tests in Rattle's repository.
We have built it there with its proofs, and it returns 7:

```text
Verdict: the bytes of operations are verified.
exit status 7
```

### The words

Rattle's assertions are richer than ours, because real memory is. It has types, sizes, alignment,
and places that hold nothing yet. The most important ones, from the table in the guide, with the
notion of Rust that comes closest:

| Assertion | What it owns | In Rust |
|---|---|---|
| `room c p` | a place for the type `c`, which need not hold a value | uninitialized memory |
| `points c q p v` | the share `q` of a place, which holds `v` | a place, or a view of it |
| `own T m v` | all that the value `v` of type `T` owns; `m` is its model | a value of type `T` |
| `place T m p` | a place with such a value, and all that the value owns | what a `Box<T>` points to |
| `shared T κ m p` | what a `&'κ T` to `p` has; it can be copied | a `&'κ T` |
| `alive τ` | a token that keeps a lifetime from ending | being inside `'τ` |

About `points` the guide says: "Any share can read, and only `whole` can write." And about `⊢`
that it "may forget part of it". So Rattle has chosen the generous answer to the question of
weakening. (The *language* is stricter than its logic, and that is Chapter 10.)

Our `points quarters place value` and Rattle's `points c q p v` differ in the `c`. And `room` is
new. A store needs only a room, because it does not care about the old value. In our toy every
place holds something.

### The steps

The proof consists of a line that enters the body, and a script. We print the script without the
first lines:

```antt
_ ← reserving "byte" "storage" refl
is_place ← learn [ "byte" ] (room_place _ _)
storing "byte" refl itself
addressing refl is_place
past_copies refl
assigning refl
past_copies refl
assigning refl
storing "byte" refl (points_room _ _ _)
past_copies refl
loading _ _ "byte" refl itself
releasing "byte" "storage" refl (mono (points_room _ _ _) itself)
returning refl
leaving [] refl (Written.plain_result G (Ty.int u8) _ (Value.int u8 (pos 7)) λ _. refl)
```

You know this shape. It is a walk, from the first statement to the last, and even some of the
names are those of our rules, which we took from here. Three things differ.

**The account has names.** We had to bring an entry to the front with `comm`. Rattle's script
gives each piece a name, such as `"byte"`, and a step says which one it uses. The idea is from
Iris, where it is called a proof mode.

**The statements are those of MIR**, the compiler's intermediate language. That is why there are
more of them than in the source: `past_copies` steps over the copies to temporaries, and
`assigning` over the two conversions of the pointer. The proof is about what the compiler will
translate, and not about what the source looks like.

**Many steps end in `refl`.** With it, AnTT computes the operands from what is known of the
variables, and checks that they are what the step expects. Chapter 6 is about this kind of proof.

And this is the account, step by step:

| Step | What happens | `"byte"` afterward |
|---|---|---|
| `reserving` | the variable gets its place, and `"storage"` is the right to give it back | `room` |
| `learn` | a fact about the address is noted, such as that it is aligned | `room` |
| `storing` | `= 0` | `points`, with 0 |
| `addressing` | `&raw mut byte`; this needs the fact from `learn` | the same |
| `assigning`, twice | pointer to number and back; the second gives `start` again | the same |
| `storing` | `store(.., 7)`; `points_room` forgets the 0, since a store wants a room | `points`, with 7 |
| `loading` | the 7 is read | the same |
| `releasing` | the end of `byte`'s scope; `"byte"` and `"storage"` are given up | gone |
| `returning`, `leaving` | the postcondition: 7 is 7 | |

Compare it with `byte_gives_seven`. The middle is the same: a store, a load, an end. What Rattle
adds is the life of the place before and after, and the honesty about addresses. A load *after*
`releasing` would find no entry with the name `"byte"`. This is how use after free looks in this
logic: not as an event, but as a missing line in an account.

### What it costs

Fourteen steps for five statements is not cheap, and this is the friendliest example that there
is. The guide has a function `byte_at`, whose body is the single line
`unsafe { *bytes.as_ptr().add(index) }`. Its proof has 67 lines, since it opens a slice, calls two
methods by their contracts, argues that the index stays in the address space, and borrows one byte
from the slice for the time of the load.

There are two ways to pay less. A block with a label can be proved alone, with a contract of its
own in `proofs/Invariants.antt`, and "the compiler proves the rest, with its loops and branches".
The guide calls this "often the shorter road". And one can put the unsafe code behind an
interface, so that it has to be proved only once. This is what the rest of the chapter is about.

What does one get for the price? In Rust, the reason why an `unsafe` block is allowed stands in a
comment. It begins with `SAFETY:`, and a person has to believe it. Here the block is proved like
any other code. `unsafe` has become a mark for "the proof is by hand", and it no longer means
"trust me".

## Lending, and getting back

Most pointers do not own what they point to. They have borrowed it. A slice's owner lends out one
element, waits, and gets it back changed. How does that look in an account?

First we need the owner of several places in a row:

```lean
/-- I own a run of places, and together they hold this list. -/
def run_of (start : Nat) : List Nat → Assertion
  | [] => fact True
  | value :: rest => points whole start value ∗ run_of (start + 1) rest
```

This is a definition by recursion on the list, and it is the usual way to describe a data
structure: it says which list a piece of memory *stands for*. (TPO, Chapter 32, has the same
definition under another name, and proves with it that `split_at_mut` is sound.)

Now lending. If I own the run, I can trade it for one of its places and *the rest of it*:

```lean
/-- All of the run except one place. -/
def all_but (index start : Nat) (values : List Nat) : Assertion :=
  match index, values with
  | _, [] => fact True
  | 0, _ :: rest => run_of (start + 1) rest
  | index + 1, value :: rest => points whole start value ∗ all_but index (start + 1) rest

theorem lend : ∀ (index start : Nat) (values : List Nat) (inside : index < values.length),
    run_of start values
      ⊢ₛ points whole (start + index) values[index] ∗ all_but index start values
```

While the place is lent out I own a run with a hole. And whatever the borrower has written, the
hole can be closed again:

```lean
theorem give_back (new : Nat) : ∀ (index start : Nat) (values : List Nat),
    index < values.length →
    points whole (start + index) new ∗ all_but index start values
      ⊢ₛ run_of start (values.set index new)
```

The two theorems together are what `&mut v[index]` means. The owner gives up a place, keeps a
claim, and when the place comes back with a new value, the owner's list has changed at one
position. Rattle's guide has the function `element_mut`, and in its contract you find the same two
halves:

```rattle
pub unsafe fn element_mut<'a, T>(all: &'a mut [T], index: usize) -> &'a mut T
    requires { index < length all.old }
    ensures lends { get_elem? all.old index ≡ Some result.old }
    ensures writes_back { all.new ≡ set all.old index result.new }
```

`lends` says what the borrower finds, and `writes_back` says what the owner gets.

One thing is missing in our model, and it is a large one. In our proof the same person lends and
takes back, and can do both at the right moments. In a real program the borrow is returned to its
owner far away from here, by a function that knows only that the lifetime `'a` has ended. So the
logic needs to speak about lifetimes. RustBelt found the way, and Rattle follows it. A lifetime is
a thing that one can own, a **token**. While I have the token, `alive`, I know that the lifetime
has not ended. To open a borrow I hand in the token and receive the place. To get the token back,
I have to put something suitable into the place. Whoever wants to end the lifetime needs the token
too, so nobody can end it while a borrow stands open. In the proofs of the guide you can see this
from afar. They say `mut_open`, then come a few steps like ours, and then `mut_close`.

The contract of such a borrow mentions a value from the future, `result.new`, the last value
before the borrow ends. Chapter 17 showed that Creusot solves this with a prophecy. Rattle has
another device. Each `&mut` has a ghost name, and who holds the borrow changes what is recorded
under this name, step by step. When the borrow ends, the lender learns the last entry, "with no
prophecy", as the documentation says. The idea is from RefinedRust. For whoever reads a contract
the difference is invisible.

### What Iris is

You will meet the name in every text on this subject. Iris is a separation logic, embedded in the
proof assistant Rocq, that one can extend. We built ours on one particular kind of property,
quarters of places. Iris is built on *any* kind that can be put together according to a few laws:
a share of a place, a token for a lifetime, a ticket in a queue, an entry in a log. It also has
**invariants**, property that belongs to nobody and that every thread may use for a moment if it
puts it back in order. That is the way to prove a lock, and it is the subject of Chapter 13.

Rattle's logic is written from scratch in AnTT, and names Iris, RustBelt and a dozen other works
as its sources. It is itself a proved piece of software. That the steps are right with regard to
what a MIR program does is a theorem, as it is for our four steps. So nobody has to trust the
logic. It is only a way to arrive at a proof.

## What a safe interface hides

`setAt` is the line that every container has somewhere inside:

```lean
/-- `unsafe { *start.add(index) = new }` -/
def setAt (start index new : Nat) : Program :=
  store (start + index) new (done 0)

theorem setAt_sets (start index new : Nat) (values : List Nat)
    (inside : index < values.length) :
    Triple (run_of start values) (setAt start index new)
      fun _ => run_of start (values.set index new) := by
  apply trading (lend index start values inside)
  apply storing
  exact returning (give_back new index start values inside)
```

Look at the statement. Its precondition says that I own memory that stands for the list `values`,
and its postcondition that I own memory that stands for `values.set index new`. There is no
address in the result that matters to anybody. Whoever uses `setAt` can think of lists, and this
is exactly the view that Chapter 7 takes of a `Vec`. The proof has three steps: lend the place,
store, take it back.

And because of the frame rule, other runs of memory stay as they are, whatever they are:

```lean
/-- Somebody else's places are not touched, whatever they are. -/
theorem others_unchanged (start elsewhere index new : Nat) (values theirs : List Nat)
    (inside : index < values.length) :
    Triple (run_of start values ∗ run_of elsewhere theirs) (setAt start index new)
      fun _ => run_of start (values.set index new) ∗ run_of elsewhere theirs :=
  frame _ (setAt_sets start index new values inside)
```

A loop is no different. This one adds up a run of places. The induction is over the list, and
`frame` sets aside the place that has just been read, while the rest of the loop runs:

```lean
/-- A loop: add up `count` places from `start` on. -/
def sumFrom (start : Nat) : (count total : Nat) → Program
  | 0, total => done total
  | count + 1, total => load start fun value => sumFrom (start + 1) count (total + value)

theorem sumFrom_sums : ∀ (values : List Nat) (start total : Nat),
    Triple (run_of start values) (sumFrom start values.length total)
      fun result => run_of start values ∗ fact (result = total + values.sum)
  | [], start, total => returning (add_fact (by simp))
  | value :: rest, start, total => by
    apply loading
    apply trading comm
    have ih := sumFrom_sums rest (start + 1) (total + value)
    intro mine others memory own beside describes
    have ⟨result, after, mine', ran, own', rest_is⟩ :=
      frame (points whole start value) ih mine others memory own beside describes
    refine ⟨result, after, mine', ran, ?_, rest_is⟩
    simp only [List.sum_cons, ← Nat.add_assoc]
    exact assoc' _ (comm _ own')
```

In Rattle, a type can say what its values own. For a type made of safe parts the compiler finds
that out by itself. For a type with a raw pointer inside you write it down, in an `impl` that is
marked `unsafe`. The tests contain a `Vec` written this way:

```rattle
pub struct Vec<T> {
    buffer: NonNull<T>,
    capacity: usize,
    len: usize,
}

unsafe impl<T> Owns for Vec<T> {
    ghost Value = { List T };
    ghost decode = { specs.decode_list T-decode };
    ghost agrees = { true };
    ghost definition = { specs.definition Self-mir T-name };
}
```

`Value` is what a contract sees: a list. `definition` is the assertion, our `run_of` for
grown-ups, with capacity, uninitialized places at the end, and the right to free the buffer. From
then on the methods have contracts about lists, and the one for `push` is a single line:

```rattle
pub fn push(&mut self, value: T)
    ensures { self.new ≡ self.old ++ [ value ] }
```

Behind it, `push` allocates, copies, frees, and writes through a pointer. The program has 125
lines, its `specs/` 82, and its proofs 1,939. This is a high price for a container, and it is paid
once. The callers of `push` never see a pointer, a share or a token. Their proofs are about lists.

This is what RustBelt proved about Rust as a whole: if every library with `unsafe` inside keeps
the promise that its types make, then safe programs that use it are safe. TPO, Chapter 32, tells
that story. In RustBelt somebody proves it about a model of the library, after the fact. In
Rattle, it is a condition for the build to pass.

### What you can use tomorrow

You do not need a proof assistant to think in this logic. A good `SAFETY:` comment is an
assertion, and it gets better if you write it as one. Compare:

```rust
// SAFETY: ptr is valid.
```

```rust
// SAFETY: we own `ptr .. ptr + len` whole: it came from `Box::into_raw` above,
// and the box was given up there. Nobody else has a share. After this line the first
// place is lent to `first`, and we touch only `ptr + 1 .. ptr + len` until it is dropped.
```

The second one says which places, what share, where the property came from, and who has it
afterward. These four questions find mistakes. If the last one has the answer "both of us", you
have found one.

And there is **Miri**, which TPO, Chapter 32, describes. It interprets a program and keeps an
account much like ours, for one run and with real data. It will not tell you that your code is
right for all inputs. It will tell you, for this input, at which line somebody used a place that
was no longer theirs.

## Common confusions

**"`∗` is the same as `∧`, with a new sign."** `P ∧ P` is `P`. `P ∗ P` is twice as much, and for a
whole place it is impossible.

**"`p ↦ 1` says that the place `p` holds 1."** It says that, and that I own the place. Without the
second half, the first could become false at any moment, by somebody else's doing.

**"Then two pointers can never be equal."** They can. What cannot be is that two owners both have
the whole of a place. Equal pointers for reading are fine, with a share each. Equal pointers in
one hand are fine as well: that owner has one entry in the account, and uses it twice.

**"The frame rule needs a proof that the function does not touch the rest."** That is contained in
the triple. If the program touched something that it has not been given, the triple would not
hold, because some choice of `rest` would be disturbed.

**"Rattle proves `unsafe` code automatically."** It does not. The script above was written by
somebody, person or model. What is automatic is the check, and the proof of the safe code around
it.

**"A proved `unsafe` block can still have undefined behavior if the caller is careless."** Its
contract says what a caller has to give. A caller that is proved as well has to show that it does.
A caller outside, through a foreign interface for example, is one of the seams that Chapter 19
warns about.

## Summary

- Facts about memory need an owner. `p ↦ v` says that I own the place and what it holds, and
  `P ∗ Q` that I own two separate things.
- From "separate" it follows that places are different, without a single inequality.
- The frame rule: whatever a proof does not mention, its program does not change. So proofs are as
  large as functions, and not as large as programs.
- A proof is a walk through the program. Each statement has a rule, and a rule changes one line of
  the account.
- Any share of a place can be read, and only the whole can be written. Rust's rule for references
  follows from that.
- A borrow is a loan: a place given away, a claim kept, a change that comes back. Lifetimes are
  tokens that keep the loan open.
- Rattle's proofs by hand are of this kind, over MIR and with named entries. They are long, and
  they are written once, behind an interface that speaks of lists.

## Exercises

1. Write the program `swap`, which exchanges what two places hold, and prove its contract. What
   does the contract look like in Rust's `std::mem::swap`, and where is the star?
   *Hint:* seven steps and a `returning`. Use `comm` where a rule needs the other place in front.
2. State and prove what `writeBoth p p` does. Why does the theorem for `p` and `q` not help?
   *Hint:* begin like `byte_gives_seven`.
3. Our logic does not allow us to forget. Prove that whoever owns the places 0 and 1 cannot trade
   them for place 0 alone. Then define an assertion `anything` with `P ∗ Q ⊢ₛ P ∗ anything`, for
   all `P` and `Q`. What have you lost if a contract ends in `∗ anything`?
   *Hint:* look at place 1. For the second part, one word is enough.
4. `sumFrom` only reads, but its theorem asks for whole places. Generalize `run_of` to a share,
   and prove the theorem again. How much of the proof changes?
   *Hint:* replace `whole` by a variable, and see what Lean says.
5. Write `getAt`, which reads one place of a run, and prove that it returns the right element and
   leaves the run as it was.
   *Hint:* `lend`, `loading`, `give_back`, and `List.set_getElem_self`.
6. Find an `unsafe` block in a library that you use, and write its `SAFETY:` comment anew, with
   the four questions: which places, what share, from where, and to whom afterward. Is the answer
   to the third one visible in the code, or does it rest on something that callers have promised?
   *Hint:* `std` is a good place to look, because its comments are careful to begin with.
