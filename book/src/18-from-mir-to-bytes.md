<!-- verified: rattle 3237c14 -->
# From MIR to Bytes

All proofs so far were about programs, and programs do not run. What runs is a file of bytes that
a compiler has made. Compilers have bugs, like everything else. In 2011 a group at the University
of Utah published what they had found by feeding random C programs to eleven compilers: more than
325 bugs that nobody had known. Every one of the eleven crashed on some valid program, and every
one generated wrong code for some other, without a word.

One of them stood out all the same. CompCert was the only compiler of the eleven that came with a
machine-checked proof. The bugs that the group found in it were in parts that the proof did not
cover. In the rest there was nothing. They had searched for six CPU-years.

A proof about a program is worth little if the last step can spoil it. This chapter follows that
last step. In Rattle the back end comes with a theorem, which relates the bytes of the finished
file to the program that was proved. You will see how such a theorem is stated, since the obvious
statement is wrong in three ways. You will read a whole verified compiler, one that fits on a
page. And you will see where the chain of proofs ends, because it does end, and not where you
might expect.

**In this chapter you will learn:**

- how to state that a compiler is correct
- why it is enough that the bytes do *less* than the source allows, and how that can go wrong
- how a compiler is proved, on an example of sixty lines
- how to use the result of a program that nobody has proved, such as a register allocator
- what a formal model of a processor is, and why it can only be tested
- which steps between your source and the hardware are still trusted

## What "correct" means

The source and the bytes have nothing in common that you could compare directly. One has names and
types, the other has registers. So a statement about them has to speak of something that both
have, and that is what they *do*.

### What can be seen

Somebody who stands outside a running program does not see its variables. They see the requests
that it makes of the operating system, the order of these, and how it ends. For a program that
only prints, this is enough:

```lean
{{#include ../../code/lean/Book/Ch18/Meaning.lean:seen}}
```

Rattle's definition is of the same kind. What can be seen of a process is the list of its system
calls with their replies, and a status: it is running, deadlocked, has panicked, has run out of
some resource, has exited with a code, or has crashed. Beside the last one stands the comment
"which MIR never allows".

Just as important is what is *not* on the list. How long the program takes, how much memory it
uses and how warm the processor gets cannot be seen in this sense. No theorem of this chapter says
a word about them.

### Less is enough

Must the two then show the same runs? That is too much to ask. Two threads print a receipt each,
one for the kitchen and one for the bar, and nobody has said which comes first. The source allows
two runs. A compiler may well arrange the work so that only one of them ever happens, and that is
no mistake. So we ask for one direction only:

```lean
{{#include ../../code/lean/Book/Ch18/Meaning.lean:refines}}
```

This is called **refinement**. The target may have fewer runs than the source, and it may have
none that the source does not have:

```lean
{{#include ../../code/lean/Book/Ch18/Meaning.lean:orders}}
```

The direction is not a matter of taste. It is the one that lets a proof travel. Suppose that you
have proved something of every run of the source. Then it holds of every run of the target:

```lean
{{#include ../../code/lean/Book/Ch18/Meaning.lean:carries}}
```

The proof is two functions, one after the other. This little theorem is the reason for the whole
chapter. A contract is proved once, about a program that people can read, and refinement carries
it to a file that nobody can read. With the arrow in the other direction you would learn that the
target can do everything the source can, and nothing about what else it may do.

There is a condition. If the source divides by zero or reads past the end of an array, a compiler
owes it nothing. For C the theorem therefore begins with "if the program has no undefined
behavior", and this is the small print in which the trouble hides, since nobody knows whether
their program meets it. In Rattle's theorem the condition is there too, under the name `IsSafe`.
The difference is that somebody has checked it. That no run of the program faults is what the
proofs of the earlier chapters have established.

### A file that does nothing

Look at the definition of `Refines` with a suspicious eye. It says "every run of the target". What
if there is none?

```lean
{{#include ../../code/lean/Book/Ch18/Meaning.lean:stuck}}
```

This is the vacuous truth that Chapter 19 will warn you about, and it is a real danger here. The
runs of a machine program are runs on a *model* of the machine. If the program reaches an
instruction that the model does not know, the model has nothing to say, and the run is not there.
A file full of nonsense would refine everything. So a compiler has to prove one thing more: that
every step of the file is a step that the model describes. In Rattle's theorem that is the first
clause, and its comment reads "No run does anything that the model doesn't describe".

### A file that never gets anywhere

The second trap concerns programs that do not end, or not yet. For them we cannot look at the
finished run. We have to look at it as it goes. Take a source that works for two steps and prints
a total, and a target that works forever:

```lean
{{#include ../../code/lean/Book/Ch18/Meaning.lean:time}}
```

An obvious idea is to compare moments. Whatever you see of the target at any time, you could also
have seen of the source at some time. The bad target passes:

```lean
{{#include ../../code/lean/Book/Ch18/Meaning.lean:moments}}
```

At each moment `forever` looks like a receipt that is not finished. The definition has no way to
say that it should have been finished by now. What is missing is a connection between one moment
and the next. While the target runs, the source has to run along, and it must get somewhere:

```lean
{{#include ../../code/lean/Book/Ch18/Meaning.lean:explained}}
```

The `clock` says, for each moment of the target, how far the source is at that moment. It may go
slowly, when one line of source takes ten instructions. It may jump, when the optimizer has
removed some work. It may not go back, and it may not stop for good. An optimized receipt has such
a clock, one that runs at double speed:

```lean
{{#include ../../code/lean/Book/Ch18/Meaning.lean:quick}}
```

The names of the fields are borrowed. They are those of Rattle's own definition, of which this is
a small copy. Here is the original, from the folder `compiler/backend/refinement`:

```antt,ignore
-- A fair run of MIR that looks the same. It may go faster or slower,
-- but it can't stand still.
pub record Explanation (may_hang : HangingCalls) (behavior : Behavior) : Type 0 where
  pub run : Run source.program
  pub starts : StartsIn (run.state 0)
  pub is_fair : IsFair (in_calls may_hang) run
  pub clock : (time : ℕ) → ℕ
  pub never_goes_back : (time : ℕ) → clock time ≤ clock (suc time)
  pub never_stops : (target : ℕ) → (time : ℕ) × target ≤ clock time
  pub explains : (time : ℕ) → Explains run (clock time) (behavior time)
```

You can read it now. New are only the word "fair", which says that no thread waits forever while
it could go on (Chapter 13), and `may_hang`, since a system call need not return.

> [!WARNING]
> One hole is left open on purpose. A call may find the stack full, and then the process dies. How
> much stack the generated code needs is not known when the contract is proved, so Rattle's
> theorem allows this end at any call. Its README draws the conclusion itself: "An executable that
> overflows immediately therefore satisfies the theorem, and only running it shows that it
> doesn't."

## A compiler small enough to read

How do you prove such a thing? The first proof of this kind is from 1967. John McCarthy and James
Painter took a compiler for sums, and a machine with an accumulator and four instructions. Ours
has a stack instead, and three operators, and Lean does the checking. The source language is the
arithmetic of a till:

```lean
{{#include ../../code/lean/Book/Ch18/Compiler.lean:source}}
```

`eval` *is* the meaning of the language. There is no other definition of what an expression should
do, so this is the part to read with care. The target is a machine with a stack and five
instructions:

```lean
{{#include ../../code/lean/Book/Ch18/Compiler.lean:machine}}
```

If an instruction finds too few numbers, the machine is stuck, and the result is `none`. The
compiler puts the code for the two operands one after the other, and the operation behind them:

```lean
{{#include ../../code/lean/Book/Ch18/Compiler.lean:compile}}
```

```lean
{{#include ../../code/lean/Book/Ch18/Compiler.lean:example}}
```

### The first attempt

The machine should start with an empty stack and end with the value on it. So let us prove that,
by induction on the expression. For numbers and variables it holds by computing. For the operators
it fails, and this is what is left of subtraction:

```lean
{{#include ../../code/lean/Book/Ch18/Compiler.lean:first_try}}
```

The message shows precisely where the thought was too narrow. When the code of `b` starts, the
stack is no longer empty. The value of `a` lies on it. But the induction hypothesis `ihb` speaks
only of the empty stack.

The statement is true, and it is too weak to be proved. You have met this in Chapter 11, where a
loop needed an invariant that says more than the contract. The remedy is the same: claim more. The
code must do its work on top of *any* stack, and leave what was there alone:

```lean
{{#include ../../code/lean/Book/Ch18/Compiler.lean:correct}}
```

One line does all three operators. It uses a lemma, that running two pieces of code one after the
other is running their concatenation:

```lean
{{#include ../../code/lean/Book/Ch18/Compiler.lean:append}}
```

And the first statement is now a special case:

```lean
{{#include ../../code/lean/Book/Ch18/Compiler.lean:program}}
```

Note what we got for nothing. The result is `some`, so compiled code never gets stuck. And if you
exchange `a` and `b` in the line for subtraction, the proof breaks, with the goal `b - a = a - b`
(Exercise 2). A real compiler has thousands of lines in which one can make that mistake.

### The same with real bytes

This was a toy. How far is it from a real file? Rattle's repository has the answer, twice. The
folder `x86-demo` contains a compiler in Lean for the same kind of expressions, over 64-bit
integers, and its result is an executable for Linux. The folder `exprc` contains the same compiler
in Rattle. Let us compile `-((1 + 2) · 7)` with the first one, and have a look at what comes out:

```text
{{#include ../../code/x86-demo/session.txt}}
```

The file has 371 bytes, of which 176 are headers. This is the beginning of its code, taken apart
again by `objdump`:

```text
{{#include ../../code/x86-demo/bytes.txt:1:12}}
```

The first line sets up a stack, and the rest until `neg` is our little compiler: the operands one
after the other, one parked on the stack while the other is computed. (This compiler begins with
the second operand.) The 150 bytes that follow divide by ten again and again, and write the
digits.

This is the statement that Lean has checked:

```lean,ignore
/-- Every fair run of `file` prints `text`, does nothing else and exits with zero. -/
def PrintsWhenRun (file : File) (text : String) : Prop :=
  ∀ h launch world, Ready h launch world →
    Correct x86Isa h .any .alone world file launch fun _ => Prints (ascii text)

def CompilerCorrect : Prop :=
  ∀ e, fits (compile e).size → PrintsWhenRun (compile e) s!"{e.eval}\n"
```

It speaks of a file, a list of bytes. On the way from there to the printed text lies everything
that happens to a file: Linux loads it, the processor decodes the instructions, the loop runs, the
system calls are made. All of that has been written down as mathematics, and it is what `Correct`
refers to. `Ready` collects what is assumed: valid settings, an open standard output, writes that
succeed.

In Rattle the theorem is the contract of a function:

```rattle,ignore
pub fn compile(expr: Expr) -> Vec<u8>
    ensures { Prints result (twin.interpret expr) }
```

> [!NOTE]
> The README of `x86-demo` makes a remark that is worth more than the example. Its expressions
> have no variables, "so the theorem would also hold of a compiler that works out the value
> itself". The theorem speaks about what the file does, and not about how honest the compiler was.
> Whoever wants that has to say it. In our toy the variables take care of it, since `env` is not
> known when `compile` runs.

## Proved passes and checked results

Our compiler is naive. A good one keeps values in registers, and since there are few of them, it
has to decide which value goes where. This is hard to do well. Rattle's allocator has about 8,000
lines: it follows the lives of values, estimates costs, splits and spills. To prove all of that
correct would be a large project, and every improvement would break the proof.

You know a way out since Chapter 1. **To check an answer is easier than to find it.** Let the
allocator do what it likes, look at what it has produced, and prove the *check*.

Here is the idea for code without jumps. A line of code computes one result from two operands.
Before the pass, the places are variables, and after it, registers. The rest is the same:

```lean
{{#include ../../code/lean/Book/Ch18/Validate.lean:lines}}
```

Suppose that somebody hands us both versions. How can we find out whether they compute the same?
We go backward from the end, with a list of facts that must hold at each point. At the end there
is one: the variable `total` is in register `r0`, say. Before a line that assigns `total`, that
fact is not needed, and two others are: the operands of the line are in the registers that the new
line reads. All other facts must still be true afterward. So neither their variable nor their
register may be the one that has just been overwritten:

```lean
{{#include ../../code/lean/Book/Ch18/Validate.lean:check}}
```

The condition in the middle is the whole art. If a register is used again too early, some fact
about it is still on the list, and the check fails. The idea is from a paper by Silvain Rideau and
Xavier Leroy (2010), and Rattle's documentation names it as the source of its own check.

That the check is right has to be proved, once:

```lean
{{#include ../../code/lean/Book/Ch18/Validate.lean:sound}}
```

Now the pass itself. It takes a search, any search, asks it for a proposal, and lets the proposal
through if the check accepts it:

```lean
{{#include ../../code/lean/Book/Ch18/Validate.lean:compile}}
```

Read the theorem and look for what it says about `search`:

```lean
{{#include ../../code/lean/Book/Ch18/Validate.lean:correct}}
```

Nothing. It holds for *every* search. Two of them will show what that means. The first is a simple
but decent one:

```lean
{{#include ../../code/lean/Book/Ch18/Validate.lean:search}}
```

To the logic this function is a black box. Ask Lean to print it, and you get only its type,
`opaque firstFree : Search`. The second one does not even try:

```lean
{{#include ../../code/lean/Book/Ch18/Validate.lean:careless}}
```

Let both loose on the bill for a table, two coffees and three cakes, with the four numbers in the
four registers at the start:

```lean
{{#include ../../code/lean/Book/Ch18/Validate.lean:example}}
```

```lean
{{#include ../../code/lean/Book/Ch18/Validate.lean:results}}
```

The good proposal goes through. It has reused `r0` as soon as nobody needed the number of coffees
any more. The careless one is refused, because the second line overwrites the first one's result.

This is how one has it both ways. The clever part can be changed every week, tuned by hand, or by
a model, and no proof has to be touched. The worst that it can do is propose nonsense and be
refused, and then the compiler needs a second plan. In Rattle's optimizer this is the rule and not
the exception. Its overview says: "Searches aren't trusted. Most passes search, and then a proved
check accepts or refuses what they found." The file of the allocator begins with the matching
sentence: "`check_alloc` decides whether its answer is used, so this pass must only be safe and
end." The check has some 900 lines, a ninth of the allocator.

> [!TIP]
> There is a price. A check may refuse something that is correct, because it does not see why.
> Ours would refuse `r1 + r0` in place of `r0 + r1` (Exercise 5). Whoever proves the pass itself
> has no such cases, and whoever checks results has to live with them.

## The theorem of a whole back end

With this you can read the statement for the real thing. Rattle's back end has three code
generators, a quick one, an optimizing one, and a plain one for whatever the others give up on.
All three prove the same property of the file that they produce, which has the name
`IsCompiledFrom`. Leaving out the bookkeeping, it says that for a safe program, on a suitable
machine:

| Clause | In words | The trap that it closes |
|---|---|---|
| `is_defined` | no run does anything that the model does not describe | the file that does nothing |
| `is_explained` | whatever you see at any moment, some run of the MIR shows, even if the process is killed | a wrong output before an early death |
| `is_allowed` | each fair run that is not killed has an `Explanation`, with its clock | the endless loop |
| `loads` | Linux accepts the file | a file that cannot start |

Two things are missing from the table. One is speed, as we said. The other is any claim that a
build *succeeds*. A compiler that always gives up would satisfy the theorem too. It would be
useless, and one notices that.

How much work is it? CompCert took three person-years and 42,000 lines of Coq when it was first
described, and that was a great achievement. By our count the folder of Rattle's back end has
about 400,000 lines of Rattle and 1.8 million lines of AnTT, without its tests. The two are not
comparable in what they prove, or in how densely they are written. But nobody will read 1.8
million lines, and with a proof nobody has to. A person reads the statement and the definitions
that it uses, which are a small part of that.

> [!NOTE]
> A program that calls foreign code, such as a C library, does not get this theorem. Its proofs
> end at the MIR. The same goes for `rattle` itself, which calls AnTT.

## A model of the machine

The theorem speaks of runs on a machine. This machine is a mathematical object, and somebody has
written it: `x86-model` in Rattle's repository. In Lean alone it has some 87,000 lines, for the
processor and for Linux as a process sees it. It covers how bytes are decoded, what each
instruction does to registers and flags, in what order the stores of one processor become visible
to another, what each system call may answer.

Is it right? This question is of another kind than all the others in this book. We can prove that
a program fits the model, but not that the model fits the silicon, because the silicon is not a
mathematical object. That is an empirical question, as in physics, and it is answered in the same
way: by experiments. The Lean version can be executed. It has been run against real processors on
a great number of instructions, and it boots Linux. And its documentation says plainly what this
is worth: "Tested, not proved", and "Like any model of this size it has bugs and lacks cases, and
the claim is false where one shows".

What form does the claim have? You can guess it by now. "Whatever a real system does, some run of
the model does too." It is refinement once more, and the chain is complete: the hardware refines
the model, on the model the bytes refine the MIR, and the MIR keeps the contract.

Two remarks on the quality of models in general:

- **A mistake in the model can be found by testing the compiler.** One of the problems that the
  group from Utah found in CompCert was of this kind. The compiler had produced a number that does
  not fit into the 16 bits which the PowerPC has for it, and only the assembler noticed. The proof
  had nothing to say, since the model of the processor did not mention that limit.
- **Processors have bugs too.** The documentation of the model lists several dozen known defects
  of Intel's and AMD's processors that it leaves out. The theorem assumes that yours has none, or
  that the operating system works around them.

> [!NOTE]
> The model exists twice, in Lean and in AnTT. The one that has been tested is Lean's. The one
> that the theorem uses is AnTT's. That the two are equal is assumed, which is one more line on
> the list of what is trusted.

## What is left

Let us put all the steps into one picture:

![From an intention to a process. Green steps are proved, red ones are tested.](../images/ch18-steps.svg)

For a compiler one expects the danger at the back, with its optimizations and its bytes. In Rattle
that part is proved. When its authors let AI agents read and attack nearly the whole compiler,
these found no miscompilation there, for programs without foreign code. The weakest link has moved
to the **front end**, the part that parses the text, finds out which method a call means, fills in
the types and writes MIR. It is not proved, and as things stand it could not be, because there is
no mathematical definition of the source language to compare it with. The same audit found about
forty bugs in it. The documentation lists those that are known and open, under the heading "It
silently runs other code than you would expect". The first entry says that a call can pick another
method than you think.

What does a proof mean in such a case? It is still true. It is a proof about the MIR, and the MIR
is what runs. But you have read the source. If the front end misreads a contract, then what is
proved is the misread contract.

The other gaps in short:

- **The compiler that you run.** The theorem is about the compiler's source. The program on your
  disk was made from that source by a chain of builds, and no verdict covers it (Appendix A).
- **What is assumed of the environment.** Linux as version 6.18 intends it, no debugger attached,
  no special files opened. Nothing checks this at run time.
- **What is under the processor.** On a Mac with Apple silicon, Rosetta translates every
  instruction of the proved file into another one. This is a second compiler, and nobody has
  proved it. For learning that does not matter. For a claim about a product it would.
- **Other targets.** The theorem knows only x86-64. One of the forks has added ARM64, and says of
  that code that it "is tested, not proved" (Appendix A). This is the right way to put it.

## Those who did it before

The idea of this chapter is not Rattle's. Three projects have shaped it, and each has drawn the
line somewhere else:

| Project | What is proved | Where it ends |
|---|---|---|
| **CompCert**, 2009 | a C compiler, pass by pass, in Coq (now Rocq); some passes by a checked result | assembly text; the assembler and the linker are trusted |
| **CakeML**, 2014 | a compiler for a dialect of ML, in HOL4, and also the machine code of the compiler itself | bytes, on a model of the processor |
| **seL4**, 2013 | not the compiler: the output of an ordinary gcc is compared with the source, function by function | bytes; the tool that compares and its solvers are trusted |

The third is the most instructive one, since it is the way for everybody who cannot change their
compiler. The authors took gcc 4.5.1 as it was. At the first level of optimization they obtained
proofs for all functions of the kernel that had been verified before. At the second level some
were missing, mostly because of what the optimizer does to loops. It is the checked result of this
chapter, applied to a whole compiler from outside.

And CakeML closes a gap that Rattle leaves open. Its compiler has compiled itself *inside the
logic*, so that the theorem holds of the very bytes that run.

## Putting it together: a promise that arrives

Take the bill of Chapter 1 once more. Each guest pays a share, and the cents that are left over
are added. This is the expression `bill` that we have compiled above, with these values in the
variables:

```lean
{{#include ../../code/lean/Book/Ch18/Together.lean:till}}
```

The promise is that nothing is lost: what is collected is the total. We prove it for the source,
where it is a fact about division, and nobody has to think of a machine:

```lean
{{#include ../../code/lean/Book/Ch18/Together.lean:source}}
```

And now for the machine code:

```lean
{{#include ../../code/lean/Book/Ch18/Together.lean:machine}}
```

Two rewrites. The first is the theorem about the compiler, and it knows nothing of bills. The
second is the theorem about the bill, and it knows nothing of compilers. Each was proved once, and
will serve for every other program and every other compiler. In the large it is the same with
Rattle: the contracts of your crate on one side, `IsCompiledFrom` on the other, and one
application that joins them.

## Common confusions

**"A verified compiler makes correct programs."** It makes programs that do what their source
says. If the source is wrong, the bytes are wrong in the same way.

**"The target must do everything that the source can."** Only the other way around. A source that
leaves something open gives the compiler a choice, and the target shows one of the possible runs.

**"Then a target without any run would be fine."** By the bare definition, yes. This is why a good
theorem also says that every step is described by the model, and that the run gets somewhere.

**"The allocator is not proved, so the result is not proved."** The result is, because the check
that accepted it is. Not proved is that the allocator finds a good allocation, or any.

**"Tested on millions of instructions is as good as proved."** It is strong evidence, and evidence
of another kind. It says nothing about the case that nobody has tried. For the step from a model
to a real processor there is nothing better.

**"With optimizations switched on, the theorem no longer holds."** It is the same theorem for all
three code generators. That is an unusual comfort: you need not choose between fast and proved.

## Summary

- A compiler is correct if whatever the target shows, the source allows. This is refinement, and
  it carries every promise about the source over to the target.
- The bare definition accepts a program without runs and one that loops forever. A clause about
  the model and a clock that never stops close the two holes. Running out of stack stays allowed.
- The proof of a pass is an induction over the program, and the statement must be strong enough to
  be used within itself: any stack, not the empty one.
- A result can be checked instead of the program that found it. The theorem then holds for every
  search, and the search can be as clever as you like.
- A model of a processor can be tested and not proved. In Rattle's chain this is one of the two
  steps that rest on tests. The other is the front end, where most of the known bugs are.
- CompCert, CakeML and seL4 came before, and each has drawn the line at another place.

## Exercises

1. Give the source language a sign, `neg`, and the machine an instruction for it. How many places
   do you have to change, and which part of the proof has to be extended?
   *Hint:* the last case of the induction is made for two operands.
2. In `compile`, let the code of `b` come before that of `a`, for all three operators. Which goals
   remain in the proof? Which of them are false, and what does that say about addition?
   *Hint:* Lean prints three goals, and you can close two.
3. Write `Expr.fold`, which replaces `num a + num b` by the sum, and so on, at every level. Prove
   that it does not change `eval`. Then prove that `compile (e.fold)` is correct, without another
   induction.
   *Hint:* match on `a.fold` and `b.fold`. For the last part two rewrites are enough.
4. Rattle's theorem allows a target to run out of stack at any time. Define `RefinesOrOverflows`
   in this sense. What becomes of `carries_over`? Write down a program that refines *every* source
   in the new sense.
   *Hint:* the conclusion needs an "or". The program is short.
5. `check` refuses `r1 + r0` for `a + b`, if `a` is in `r0`. Repair this for the operators for
   which it is right, and extend the proof.
   *Hint:* do not touch `before`. Try it a second time with the operands exchanged, and use its
   theorem.
6. Take a service that you work on and write down its chain, from the text in the repository to
   the process that customers use: compiler, base image, libraries, configuration, deployment.
   Mark each step as proved, checked, tested or hoped for. Where were the last three incidents?
   *Hint:* a checksum is a check. So is a type checker for the configuration, if you have one.
