<!-- verified: rattle 3237c14 -->
# Chapter 19 · What the Proof Does Not Say

Two days after Rattle was published, Modestas Valauskas looked at one of its showpieces, the
parser of its own compiler, and found three programs that it refuses and should not. The parser
has a machine-checked proof. The proof was correct, and the checker had not been fooled. The
mistakes were in the specification. It said something slightly different from what its authors
wanted, and the parser did exactly what it said.

This is the normal case. When a verified program is wrong, the first place to look is the
statement. Then come the edges, where the proved part meets the rest, and only then the prover.
Chapter 1 promised that a proof reduces what you must read. This chapter is about reading that
rest well, because now everything hangs on it.

It is written for the person who reviews. You will not need to prove much here. You will need to
look at true theorems and ask what they are worth, which is a skill of its own, and one that
people who write good tests have already.

**In this chapter you will learn:**

- how a proof can be right and the program wrong, on a real case
- six ways in which a statement says less than it seems to, all accepted by a checker
- three questions that test a specification before anybody proves it
- why a wrong program is the best test of a contract
- how to review a contract, with a checklist of one page
- which requirements do not belong in a contract at all

## A true theorem about the wrong thing

### Three programs that should parse

Here is the first of the three findings. In front of the arm of a `match` you may write a hint to
the compiler, such as `#[allow(unreachable_patterns)]`. Rattle's parser accepts this:

```rust
match c {
    #[allow(unreachable_patterns)]
    1 => 1,
    _ => 0,
}
```

If the arm begins with a character instead of a number, `'a' => 1`, the parser reports an error.
The other two are of the same size. `trait Shown: spec {}` is refused, where `spec` is the name of
a trait, and `trait Shown: spec + Sized {}` is accepted. And a function that returns `impl Copy`
and is meant for a certain processor is refused if the clause `for "x86-64-v3" { .. }` follows the
type, and accepted if an `ensures` stands between the two, or if the function returns a `u8`.

None of these will hurt anybody. A parser that refuses too much is a nuisance, and a parser that
accepts too much would be a danger. They are interesting because of the place where they were
found. The post does not dispute the proof. It says that "by definition the parser is correct",
and draws the conclusion that this chapter is about: "Formal verification proves that a parser
does what its specification says. It can't prove that the specification says what its authors
meant."

### Where the mistake is

The specification is public, so we can look. It is a grammar, written in AnTT. A hint may hold
almost anything between its brackets, and the grammar walks over the tokens until it finds the
closing one. On the way it looks out for things that must not be there, since a hint "can't hide
code or a contract". These are the lines that matter (from Rattle's `specs/Hints.antt`, Apache
2.0, shortened):

```antt
-- It and the next token may be one that we don't know, like `cr".."`.
at_prefix = second_is Quoted and non (next "=" or next "(" or next "," or at OpenExpression)

after_bracket (suc limit) input =
    let later = after_bracket limit (after_token input) in
    if at_stray input then None
    else if next "]" input then Some (after_token input)
    else later
```

One of the stray things is a prefix that the parser does not know. Rust has literals such as
`b"till"` and `c"till"`, and may get more of them. So if some word stands before a quotation mark,
the grammar would rather refuse than guess. `at_prefix` asks for that. It looks at *two* tokens,
the one that is next and the one after it.

Now read the last three lines again, and imagine that the next token is the closing bracket. The
first question is whether something stray stands here. To answer it, the grammar looks at the
bracket and at the token behind it, which is no longer part of the hint. If that is a quoted
literal, the answer is yes:

```text
#[ allow ( unreachable_patterns ) ] 'a' => 1
                                  ^ ^
                        the next token, and the one after it: an unknown prefix?
```

The test for the end comes one step too late. Exchange the two questions and the mistake is gone.

The other two findings are cousins of the first. In both, the grammar has to decide with a small
look ahead whether a bound of a type goes on:

```antt
at_clause =
    next "requires"
    or next "ensures"
    or next "ghost"
    or next "for" and second_is Quoted
    or (at_word (codes "always") or .. or at_word (codes "spec") or ..)
      and (second "{" or second_is Identifier)

at_bound =
    at Lifetime
    or next "("
    or next "?"
    or next "for"
    or next "use" and second "<"
    or at_plain_path and non at_clause and non at_logic
```

(From `specs/Lookahead.antt` and `specs/Grammar/Types.antt`, Apache 2.0, shortened at the dots.)
With `spec {` in front of it, the grammar believes that a contract begins, and not a bound. With
`for "x86-64-v3"` in front of it, it believes that another bound begins, as in
`for<'a> Fn(&'a str)`. That a `for` with a quoted text is something else is known, and it stands
in `at_clause`. But the condition `non at_clause` was attached to the last alternative only.

If you have ever written a parser, you have made these mistakes. That is the point. A grammar in a
logic is still a piece of text that somebody wrote, with cases, an order of cases, and conditions
that apply to some of them. It is shorter than the program, 7,800 lines against 13,800. It is not
of another nature.

### The same mistake in forty lines

It is worth seeing how such a thing passes a proof, so here is a small model. The tokens:

```lean
inductive Token where
  /-- A word, such as `allow`. -/
  | word (text : String)
  /-- A literal in quotes, such as `'a'`. -/
  | quoted (text : String)
  | number (n : Nat)
  /-- The bracket that ends the hint. -/
  | close
  | arrow
deriving DecidableEq, Repr

open Token
```

The specification, with the two questions in the order of the original:

```lean
/-- A token and a quoted literal right behind it, which together may be something that we
do not know, like `cr".."`. -/
def atPrefix : List Token → Bool
  | _ :: quoted _ :: _ => true
  | _ => false

/-- The specification: what is left after the closing bracket. -/
def afterBracket : List Token → Option (List Token)
  | [] => none
  | token :: rest =>
    if atPrefix (token :: rest) then none
    else if token = close then some rest
    else afterBracket rest
```

And a parser. It does not cut the list. It counts positions in an array, as a fast parser would:

```lean
/-- The parser. It counts, where the specification cuts. -/
def bracketAt (tokens : Array Token) (i : Nat) : Option Nat :=
  if h : i < tokens.size then
    let strayed := match tokens[i + 1]? with
      | some (quoted _) => true
      | _ => false
    if strayed then none
    else if tokens[i] = close then some (i + 1)
    else bracketAt tokens (i + 1)
  else none
```

That the two agree, on every input, is a theorem with an induction in its proof. We print only
what it says:

```lean
theorem parser_is_right (tokens : Array Token) (i : Nat) :
    (bracketAt tokens i).map (tokens.toList.drop ·)
      = afterBracket (tokens.toList.drop i) := by
```

This is a real result. Somebody who changes the parser and gets an index wrong will hear about it.
And here are the two inputs:

```lean
/-- `allow(x)] 1 =>` -/
def beforeNumber := [word "allow", word "x", close, number 1, arrow]

/-- `allow(x)] 'a' =>` -/
def beforeLetter := [word "allow", word "x", close, quoted "a", arrow]

example : afterBracket beforeNumber = some [number 1, arrow] := by decide
example : afterBracket beforeLetter = none := by decide
```

The proof and the parser agree about the second line. They are both wrong, in the only sense that
matters to a user, and nothing in the theorem could tell.

What would have told? Not a better proof of the same statement. What was missing is a *second*
statement, one that says in other words what the authors had in mind. For a hint that is easy to
say, since a hint is defined by it: you can leave it out.

```lean
/-- What everybody meant: a hint can be left out, whatever follows it. -/
def HintsAreIgnored (skip : List Token → Option (List Token)) : Prop :=
  ∀ rest, skip (word "allow" :: word "x" :: close :: rest) = some rest

theorem not_what_was_meant : ¬ HintsAreIgnored afterBracket := by
  intro claim
  exact absurd (claim [quoted "a"]) (by decide)
```

This is not a theorem about the parser. It is a theorem about the specification. Whoever tries to
prove it fails, and the goal at which they get stuck shows the case. With the questions exchanged
it goes through in two lines:

```lean
def afterBracket' : List Token → Option (List Token)
  | [] => none
  | token :: rest =>
    if token = close then some rest
    else if atPrefix (token :: rest) then none
    else afterBracket' rest

theorem as_meant : HintsAreIgnored afterBracket' := by
  intro rest
  simp [afterBracket', atPrefix]
```

Rattle's side came to the same thought. Reading the three findings, Sujay Jayakar, one of its
creators, wondered "if there's a good way to articulate higher level theorems about the parser
that would help prevent these types of bugs in the spec". For hints, `HintsAreIgnored` is such a
theorem.

Remember this step, because it is the strongest tool of the chapter. A specification is a
definition like any other, and you can prove things about it. Those that a user would call obvious
are the right ones to try.

### Other witnesses

One case proves nothing about the others, so here are two studies.

In 2017, Pedro Fonseca and three colleagues published a study of three verified distributed
systems, IronFleet, Verdi and Chapar. They had spent more than eight months looking for mistakes
in what was proved, the protocols, and found none. In the same systems they found 16 bugs
elsewhere. Eleven were in the thin layer of code that connects the proved part with clients,
network and disk. Two were in specifications, and the others in the tools around the prover.

One of the two in specifications is instructive. IronFleet's server makes sure that a request
which arrives twice is carried out only once. The specification did not mention this. The authors
changed seven lines of the program, so that it no longer did so, and the changed program was still
accepted. The developers answered that they knew, that the specification had never been meant to
promise it, and added a comment that says so. Nobody was wrong, and a user could still have been
badly surprised.

The second is Cedar, which Chapter 1 mentioned. Its authors write: "While carrying out proofs, we
found and fixed 4 bugs in Cedar's policy validator, and DRT and PBT helped us find and fix 21
additional bugs". The two abbreviations stand for differential random testing and property-based
testing. Proofs and tests look in different places, and a team that has the choice should not
choose.

## Six ways to say too little

Every theorem in this section is true, Lean accepts it, and none of them says what its name says.
A checker has no opinion about that. The six kinds are easy to tell apart once you have seen each
of them, and you will meet all of them in contracts that a machine has written, because every one
of them makes a proof *easier*.

### Vacuous: nobody may call it

```lean
structure Bill where
  total : Nat
  paid : Nat

def Bill.IsOpen (bill : Bill) : Prop := bill.paid < bill.total

/-- There is something to give back. -/
def Bill.IsRefundable (bill : Bill) : Prop := bill.IsOpen ∧ bill.total < bill.paid

def refund (_ : Bill) : Nat := 1000000

theorem refund_is_exact (bill : Bill) (allowed : bill.IsRefundable) :
    refund bill = bill.paid - bill.total := by
  simp only [Bill.IsRefundable, Bill.IsOpen] at allowed
  omega
```

The function gives back a million cents, whatever was paid, and it is proved to be exact. The
mistake is in `IsRefundable`. A bill is open if less was paid than is due, and there is something
to give back only if more was paid. No bill is both. The theorem holds for all refundable bills,
and there are none.

Such a statement is called **vacuous**, or empty. From a condition that nobody can meet everything
follows (Chapter 3 had the reason, a function out of the empty type). In this example you see it
at once, because the two definitions stand side by side. In a real contract one half stands in the
`requires`, and the other in the invariant of a type that somebody else wrote. Rattle's
documentation has a list of such traps, under the heading "Contracts that mislead", and one of
them is hard to find by reading: "A precondition on the locks that a thread holds can contradict
itself, and then any body meets the contract."

The remedy is a question, and its answer can be proved: *can anybody meet the precondition?*

```lean
/-- The question that finds it: can anybody meet the precondition? -/
theorem nobody_may_call (bill : Bill) : ¬ bill.IsRefundable := by
  simp only [Bill.IsRefundable, Bill.IsOpen]
  omega
```

If the answer were yes, the proof would be an example, one bill for which the condition holds. Ask
for such an example with every contract. A caller that is proved as well gives one for free, since
it has to show the precondition at the place of the call. This is a good reason to verify at least
one caller of everything that you verify.

### Half of it

```lean
/-- Cheapest first. -/
def Ordered : List Nat → Prop
  | a :: b :: rest => a ≤ b ∧ Ordered (b :: rest)
  | _ => True

def sortPrices (_ : List Nat) : List Nat := []

theorem sortPrices_sorts (prices : List Nat) : Ordered (sortPrices prices) :=
  trivial
```

A sorted list is in order, and so the function that forgets everything sorts. The statement is not
wrong. It is one half of what sorting means, and the other half, that the result has the same
elements as the input, was so obvious that nobody wrote it down.

This is the easiest of the six to commit, and a language model commits it as easily as a person.
The usual missing halves are these. *What stays the same*: a function that raises one price may
have deleted the others. *What relates the output to the input*: `Ordered` speaks only of the
result, and a clause that does not mention an argument is suspicious. *What happens in the other
case*: a contract for a lookup that says a lot about `Some` and nothing about `None` is met by a
function that always returns `None`. Rattle's documentation has that one too: "An impl of
`Display` can meet its contract by returning an error."

### Captured: a name that is a new name

In Rust, a constant in a pattern is compared:

```rust
/// The most that one guest may owe, in cents.
const LIMIT: u32 = 50_000;

fn is_the_limit(owed: Option<u32>) -> bool {
    matches!(owed, Some(LIMIT))
}

fn main() {
    println!("{}", is_the_limit(Some(7)));
    println!("{}", is_the_limit(Some(50_000)));
}
```

```text
false
true
```

In Lean, and in most languages of its family, a name in a pattern that is not a constructor is a
new variable. It does not matter that there is a definition of the same name:

```lean
/-- The most that one guest may owe, in cents. -/
def limit : Nat := 50000

/-- warning: Variable name `limit` is not explicitly referenced. -/
#guard_msgs (substring := true) in
def IsTheLimit : Option Nat → Prop
  | some limit => True
  | none => False

theorem seven_is_the_limit : IsTheLimit (some 7) := trivial
```

So 7 is the limit, and so is everything else. Lean's linter has noticed that something is odd,
since the variable is never used, and the warning is recorded in the file. AnTT is more explicit
about the same definition:

```text
ch19_captured.antt:11:18: warning: this pattern binds a variable spelled like a definition: `limit` matches everything here. (in `IsTheLimit`)
  `limit` is not a `pattern abbrev`, so it is not matched; for a variable, write another name, or `_`
```

In a clause of Rattle the same thing happens, and there you hear nothing. The documentation says
so: "The compiler accepts each of these with no warning", and the first on the list is that
"`Some LIMIT` matches any `Some`." The author of such a clause has written `LIMIT` in capitals, as
Rust taught them, sees their constant, and sees a green build. The right way to write it is an
equation, `result ≡ Some types.LIMIT`. If you review contracts and want to remember one rule of
thumb: *in a clause, a pattern takes apart, and an equation compares*.

The general form of this trap is that a name means something else than you think. An import can
bring in another `sorted`, a crate can define its own `≤`. When a statement matters, follow its
names to their definitions.

### Arithmetic of another kind

```lean
def change (total paid : Nat) : Nat := paid - total

theorem change_is_exact (total paid : Nat) : change total paid = paid - total := rfl

/-- info: 0 -/
#guard_msgs in
#eval change 5000 20      -- a bill of 50 euros, paid with 20 cents

example : ¬ ∀ total paid, total + change total paid = paid := by
  intro claim
  exact absurd (claim 1 0) (by decide)

example (n : Nat) : n / 0 = 0 := Nat.div_zero n
```

The first theorem looks like the perfect contract. It is an equation, it speaks of all inputs, and
it says that the change is what was paid minus what was due. But it is a statement about natural
numbers, and there `20 - 5000` is 0. Somebody pays a bill of fifty euros with twenty cents, the
till says that there is no change, and by the theorem this is exact. AnTT has the same arithmetic:

```antt
underpaid : 20 - 5000 ≡ 0
underpaid = refl

by_nobody : 1000 / 0 ≡ 0
by_nobody = refl
```

There are good reasons for these definitions, which TPO, Chapter 2, mentions: in a logic every
function has to return something. But a reader brings the arithmetic of school along. So whenever
a contract has a `-` or a `/`, ask what it means at the edge. Often the way out is not to use
them. `total + change ≡ paid` says the same thing, cannot be misread, and is false in general, as
the first `example` in the listing shows. That is what you want: now the proof fails, and somebody
has to write down that the guest must have paid enough.

### Blind: equal, as far as one can see

```lean
structure Receipt where
  guests : List String
  total : Nat

/-- What a receipt stands for. -/
def Receipt.model (receipt : Receipt) : Nat := receipt.total

def reprint (receipt : Receipt) : Receipt := { receipt with guests := [] }

theorem reprint_changes_nothing (receipt : Receipt) :
    (reprint receipt).model = receipt.model := rfl
```

A contract speaks about values through a model (Chapter 7 is about models), and a model leaves
things out. It has to, for nobody wants to read about the capacity of a vector. But whatever it
leaves out is free. The reprinted receipt has lost its guests, and "changes nothing" is true of
all that the model knows.

Here too the real case is better than the invented one. In a clause of Rattle, one cannot see what
is inside a `Cell`. It follows, in the words of its documentation, that "`result ≡ a` holds of a
function that takes two cells and returns `b`." The clause is an equation, it names the right
argument, and it is met by the wrong result. So if an equation is between values of a type that
you do not know, ask what equality sees of it.

### Not forever: only if it returns

The last of the six is about time. Take programs that may need any number of steps, or all of
them:

```lean
/-- A program that needs an unknown number of steps: `none` as long as it is running. -/
def Program (α : Type) := Nat → Option α

/-- If it returns, then with a result like this. -/
def Partly {α : Type} (program : Program α) (good : α → Prop) : Prop :=
  ∀ steps result, program steps = some result → good result

def spin : Program Nat := fun _ => none

theorem spin_finds_the_answer (question : Nat → Prop) : Partly spin question := by
  intro steps result returned
  contradiction
```

`Partly` says: *if* the program returns, the result is good. A program that never returns has kept
this promise for every notion of "good" that there is. It finds the answer to all questions.

This is not an academic trap, for in Rattle it is the default. A function with an `ensures` and
nothing else may panic or never return. The marks `#[never_panics]` and `#[total]` take these ways
out, and a `#[total]` function that has an `ensures` means what most readers think that every
`ensures` means. Rust programmers know the shape of the problem: `fn answer() -> u64 { loop {} }`
has the right type.

### What the six have in common

| Kind | The statement | What it leaves open | The question that finds it |
|---|---|---|---|
| Vacuous | holds for no input | everything | Who can call it? Show one. |
| Half | says one of two things | the other one | Which wrong result would pass? |
| Captured | names something else | the constant that you meant | Where is this name defined? |
| Arithmetic | computes at the edge | what happens there | What is this for 0, and for too little? |
| Blind | compares models | what the model omits | What does equality see? |
| Not forever | begins with "if it returns" | panics and loops | What if it does not? |

In each row the program has more freedom than the reader believes. This is the one idea behind the
table. A specification is a set of allowed behaviors, and the reader has a set in mind. If the
written one is larger, wrong programs pass, and nobody gets a message. If it leaves out something
that the reader wanted, as the grammar did with `'a'`, somebody will complain. So the mistakes
that announce themselves are the harmless ones.

## Testing a statement

You can test a contract before there is a proof, and even before there is a program. This is worth
a habit, since at that point a change costs nothing.

### Three questions

1. **Is there an input that meets the precondition?** Take the most ordinary one that you can
   think of, and prove that it does. If the proof is hard, something is wrong already.
2. **Is there an output that meets the postcondition, for that input?** If there is none, nobody
   will ever write the program. This mistake is less dangerous, because somebody will notice, but
   it can cost an agent a night.
3. **Is there an output that should be refused, and is not?** This is the one that people forget,
   because it takes a bad mind. Think of the laziest function that has the right type: the empty
   list, zero, the unchanged argument, `None`.

For the bill of Chapter 1, the first two are answered by `split 1000 3`, which is
`[334, 333, 333]`. The rest of this section is about the third.

### A contract against wrong programs

Good wrong outputs do not come from thinking hard. They come from wrong programs, and those are
easy to make: take the right one and break it. In testing this is called **mutation**, and the
broken programs are the **mutants**. It is a way to test a test suite, and it works for a contract
just as well.

Here are the three clauses of `Fair`, in a form that can be run:

```lean
/-- A clause of the contract, as a test that can be run. -/
structure Clause where
  name : String
  holds : (total guests : Nat) → List Nat → Bool

def clauses : List Clause := [
  ⟨"count", fun _ guests shares => shares.length == guests⟩,
  ⟨"exact", fun total _ shares => shares.sum == total⟩,
  ⟨"close", fun _ _ shares => shares.all fun a => shares.all fun b => a ≤ b + 1⟩]
```

And here is `split`, broken in seven ways:

```lean
structure Mutant where
  name : String
  run : (total guests : Nat) → List Nat

def mutants : List Mutant := [
  ⟨"the original", split⟩,
  ⟨"forgets the remainder", naive⟩,
  ⟨"a cent more for all", fun total guests => List.replicate guests (total / guests + 1)⟩,
  ⟨"counts the waiter", fun total guests => split total (guests + 1)⟩,
  ⟨"the first pays the rest", fun total guests =>
    (total / guests + total % guests) :: List.replicate (guests - 1) (total / guests)⟩,
  ⟨"nobody pays", fun _ _ => []⟩,
  ⟨"nobody pays anything", fun _ guests => List.replicate guests 0⟩,
  ⟨"the last pay more", fun total guests => (split total guests).reverse⟩]
```

We try every mutant on all bills up to 40 cents, with one to six guests, and list the clauses that
refuse it at least once:

```lean
/-- The clauses that refuse a mutant for some small bill. -/
def refusedBy (mutant : Mutant) : List String :=
  clauses.filterMap fun clause =>
    let passes := (List.range 41).all fun total => (List.range 6).all fun others =>
      clause.holds total (others + 1) (mutant.run total (others + 1))
    if passes then none else some clause.name

/--
info: the original: []
forgets the remainder: [exact]
a cent more for all: [exact]
counts the waiter: [count]
the first pays the rest: [close]
nobody pays: [count, exact]
nobody pays anything: [exact]
the last pay more: []
-/
#guard_msgs in
#eval for mutant in mutants do IO.println s!"{mutant.name}: {refusedBy mutant}"
```

Such a table can be read in two directions. **Read the columns** and you learn which clauses do
some work. Every clause of `Fair` is the only one to refuse some mutant: without `count` the
waiter gets a share and nobody notices, without `exact` the remainder is lost, and without `close`
the first guest pays all of it. So none of them can go. A clause that never stands alone is not
necessarily useless, but you should know why it is there.

**Read the rows** and look for empty ones. The original has an empty row, as it should. The last
mutant has one too, and this is a finding. If the last guests pay the extra cent instead of the
first, the contract does not object.

Is that a mistake? The table cannot tell you, and neither can a prover. It is a question for the
person who wants the till. Perhaps it does not matter who pays the cent. Perhaps the receipt is
printed in the order of the shares, and somebody relies on it. But now the question has been
asked, and before the program is in use. In the first case write it down, as IronFleet's
developers did. In the second case the contract needs a fourth clause (Exercise 3).

With a language like Rattle or Verus you do not even need clauses that run. Break the body, build,
and see whether the prover objects. The instructions that come with Rattle for language models
recommend just this: "A contract can be too weak and still prove. Cover each case of the result
and the new state, then break the body on purpose and check that the build refuses it." One thing
needs care. A prover that gives up has not refuted anything. If a mutant is refused, look at the
message, and make sure that it is about the clause that you expected, and not about a loop
invariant that no longer fits.

### How much freedom is left?

Mutants are samples. For a small contract we can do better, and ask for *all* outputs that it
allows:

```lean
/-- `Fair` leaves open who pays the extra cent, and nothing else. -/
theorem fair_leaves_no_choice (total guests : Nat) (shares : List Nat)
    (some_guest : 0 < guests) (fair : Fair total guests shares) :
    shares.Perm (split total guests) := by
```

`List.Perm` says that one list is a rearrangement of the other. So whatever program meets `Fair`,
its shares are those of `split`, in some order. The last row of the table was the only kind of
freedom that there is, and nobody needs to look for another mutant. (The proof takes about seventy
lines. It is in the repository, and uses nothing but counting.)

Not every contract can be pinned down like this, and not every contract should be. "Some receipt
number that has not been used" is a perfectly good promise. But the question is always useful: *is
the result determined, up to what?* If the author of a contract cannot answer it, the contract is
not finished.

A theorem of this kind plays the same role as `HintsAreIgnored` for the parser. Fonseca and his
colleagues recommend both techniques of this section to anybody who writes specifications. They
call them negative testing and specification checking. With the first, a small tool found changes
like those seven lines in IronFleet by trying at random, once it had been told where to look.

### A second opinion

A specification can often be run. `#eval` runs `afterBracket`, and AnTT computes with `antt nf`.
Then you can compare it with something that exists already: the old implementation, the parser of
`rustc`, the spreadsheet in the accountant's office. Feed both the same inputs, by the thousands,
and look at the differences. This is **differential testing**. It needs no proof and no idea of
what might be wrong. The source code of a few hundred ordinary crates, read by both parsers, might
well have turned up a character behind an attribute.

If nothing exists to compare with, let two people write the specification, without talking to each
other, and prove that the two are equivalent. Where the proof gets stuck, the two have understood
the task differently, and that is a conversation you want to have early. With language models a
second author costs little. But two answers from the same model to the same question are not two
opinions. Give the second one another source, for example the documentation for users in place of
the ticket.

## Reviewing a contract

Suppose that an agent has sent you a change: two hundred lines of code, four hundred lines of
proof, and a contract. The build is green. You have twenty minutes. This is what to do with them.

**First, look at what changed in the statement.** In Rattle that is the clauses in the headers and
the folder `specs/`, and in Lean it is the theorems that you care about, and the definitions that
they use. If that difference is empty, the change is about how, and not about what. The checker
has read it for you, and you may read the code for other reasons, or not at all. If it is not
empty, spend your twenty minutes there. A weakened `ensures` is the first thing to look for, since
it is the cheapest way to make a difficult proof disappear. So is a strengthened `requires`.

**Then go through the contract with this list:**

| Look at | Ask |
|---|---|
| Names | Where is each one defined? Is any of them new in a pattern? Does the name promise more than the definition? |
| Precondition | Who can meet it? Is there an example, or a verified caller? |
| Every result | Is each case of the result mentioned: `None`, `Err`, the empty list? |
| Every argument | Does the postcondition mention each one? If not, why not? |
| What stays | For everything that may be changed: which parts must not? |
| Lazy answers | Does the empty list pass, or zero, or the unchanged input? |
| Edges | What do `-` and `/` mean here? What about 0, 1 and the largest number? |
| Units | Cents or euros, bytes or characters, first index 0 or 1? |
| Equality | What does it see of these types? |
| Ending | May it panic? May it loop? May it do IO? |
| Freedom | Is the result determined? If not, is what is left open meant to be open? |
| Trust | Which axioms does the verdict print? Are there new ones? |

It fits on one page, and you will not need all of it each time. If you keep only two of the
questions, keep the ones about lazy answers and about what stays.

**Last, ask for a mutant.** Pick the line of the program that you would be most afraid to get
wrong, break it, and run the check. This takes two minutes, and it is the only item on the list
that nobody can answer with a well-written paragraph. If the change was made by an agent, you can
demand it as a part of the delivery: the contract, the proof, and a list of broken versions with
the message that refused each. Chapter 20 builds a workflow on that.

> [!TIP]
> Read a contract aloud as a permission and not as a promise. In place of "the result is sorted"
> say "it may return anything, as long as that is sorted". The hole is much easier to hear.

## Outside the statement

Some requirements will not be in the contract, however good it is.

**What the language of contracts cannot say.** Rattle's threat model is clear about it: "We make
no claims about time, memory usage or side channels". A verified function may take an hour, and a
verified comparison of passwords may tell an attacker by its duration how many characters were
right. It goes further: "the backend's theorem allows a stack overflow at any call. This means
that a program that overflows its stack immediately satisfies any contract, so you still need to
run it to know that it makes progress." That is our sixth kind again, at the scale of a whole
compiler. For these things you need measurements, tests, and monitoring, as before.

**What nobody can write down.** That the till is easy to use on a busy evening, that the receipt
is clear, that a tip should perhaps not be divided at all. Some of it could be specified with much
effort, and the result would be longer than the program and as likely to be wrong. In the answer
that was quoted above, Sujay Jayakar also wrote that "capturing the developer's intent (including
what would surprise them) in a formal spec is still a big open design problem."

**The world beyond the edge.** A contract about IO ends at the system calls. What the disk does,
what the other service answers, and whether the clock is right are assumptions, and assumptions
can be false. Eleven of the 16 bugs in the study of 2017 were at this seam.

**The prover itself.** Soundness bugs exist, in every system that this book names, and Chapter 14
told the story of some. They deserve attention from those who build provers. For those who use
them they are far down on the list. The more ordinary danger is the script around the prover. In
the same study, a build tool of IronFleet misread the prover's output after a crash, and from then
on *every* program was reported as verified, including one that asserted `false`. So keep one
false theorem in your build, and let the build fail if it is ever accepted. The code of this book
does so: programs that must be refused are checked on every run, like those that must be accepted.

## Common confusions

**"The specification had a bug, so the proof was worthless."** Rattle's parser does what 7,800
lines of specification say, on every input, and the three findings concern programs that it
refuses. What was left to find was in the part that people can read, and an outsider found it.
That is how it is supposed to work.

**"A longer contract is a stronger contract."** Only if the clauses say different things. Ten
clauses about the length of the list say less than one about its elements. Length is a cost, for
it is what a reviewer has to read.

**"If the precondition is too strong, some caller will complain."** Only a caller that is itself
verified. An ordinary program calls the function anyway, and then nothing is promised to it.

**"The tests pass, so the specification must be right."** The tests check the program. If program
and specification share a misunderstanding, both agree with each other. Tests help here if their
expected results come from somewhere else.

**"All mutants are refused, so the contract is complete."** All of *these* are. A uniqueness
theorem speaks about all programs, a list of mutants only about its members.

**"An equation is as precise as it gets."** It is, if you know what both sides mean.
`change = paid - total` is an equation, and it is the wrong one.

## Summary

- A proof connects a program with a statement. Whether the statement is what you meant is outside
  of it, and in practice this is where mistakes in verified programs are found, together with the
  seams to unverified code.
- Six kinds of weak statements: vacuous, half, captured, computed with another arithmetic, blind
  to a part of the value, and valid only if the function returns. A checker accepts all six.
- A statement that allows too much is silent. One that allows too little makes somebody complain.
- Test a specification with three questions: who can call it, what can it return, and which wrong
  answer passes. The best source of wrong answers is a program that you broke yourself.
- A specification is a definition, so you can prove things about it: that hints can be left out,
  or that the result is determined up to its order.
- When you review, read the difference in the statement first, then the contract, then ask for a
  mutant.
- Time, memory, side channels, usability and the outside world stay outside, and need the methods
  that you already have.

## Exercises

1. Complete the contract of `sortPrices` so that a program that returns the empty list is refused,
   and prove that it is. Somebody proposes to require only that the result is as long as the
   input. Which lazy program passes?
   *Hint:* `List.Perm`, and `decide` for a list of one price. For the second part, think of zeros.
2. Add two mutants to the table: one in which the first guest pays everything and the others pay
   nothing, and one that is refused by `count` and `close`, but not by `exact`. Write down the
   rows before you run them.
   *Hint:* for the second, start from the first and invite one guest too many.
3. The owner of the restaurant decides that the first guests pay the extra cent. Add a clause to
   `Fair` that says so without mentioning `split`, and prove that the result is now determined
   completely.
   *Hint:* the shares never rise. `List.Pairwise`, `fair_leaves_no_choice`, and
   `List.Perm.eq_of_pairwise`.
4. State what `change` should promise, without a subtraction. Which precondition do you need?
   Prove it. Then ask the first of the three questions about your precondition.
   *Hint:* the proof is `omega`.
5. Repair `bracketAt`, so that it meets `afterBracket'`. How much of the proof of
   `parser_is_right` has to change?
   *Hint:* exchange two lines, and try before you think.
6. Take a function that you know well, from a library that you use, and write its contract from
   the documentation alone. Then look for the laziest implementation that meets it. Is the hole in
   your contract, or in the documentation?
   *Hint:* functions that return an `Option` or change their argument are the most rewarding.
