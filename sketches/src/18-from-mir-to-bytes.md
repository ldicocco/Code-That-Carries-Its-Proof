# From MIR to Bytes

> [!NOTE]
> **Sketch, 26 December 2026.** Closes Part IV. Builds on Chapters 13, 14 and 17. Teaches:
> what it means for a compiler to be correct, refinement, validation of an untrusted
> optimizer, a model of a processor, the remaining gap. Volatility: medium. Checked against:
> Rattle `3237c14` (`compiler/backend/refinement/README.md`, `examples/exprc`,
> `x86-model/x86-demo`, the threat model). Plan: Section 5.

All proofs so far were about programs. Programs do not run. What runs is a file of bytes that
a compiler made, and compilers have bugs. In 2011 a group in Utah generated random C programs
and compared what eleven compilers made of them. They reported more than 325 bugs that had
not been known, and every compiler that they tested was found to crash and to generate wrong
code silently. One compiler stood out: the parts of CompCert that had been proved correct
gave them nothing to report.

If you cannot trust the last step, the proof before it covers a program that nobody runs. This
chapter follows the last step in Rattle, where the compiler's back end comes with a theorem.
The theorem relates the bytes to the program that was proved, and it does so on a model of
the processor and of Linux.

**In this chapter you will learn:**

- how to state that a compiler is correct
- why it is enough that every behavior of the executable is a behavior of the source, and why
  the direction matters
- the difference between a proved pass and a checked result
- what a formal model of x86-64 is, and how one gains confidence in a model
- which steps between your source and the processor are still trusted
- how a small verified compiler looks from the inside

## What "correct" means for a compiler

Plan:

- A run and what can be observed of it: system calls, their order, how it ends. Not time, not
  memory.
- Refinement: each fair run of the executable corresponds to a run of the MIR. The other
  direction is not needed when the source allows several behaviors.
- Undefined behavior as the usual escape clause: "if the source has none". Here the condition
  has been proved, which is why the theorem has no small print about it.

## A compiler small enough to read

Plan:

- Arithmetic expressions to a stack machine, with a correctness proof, in Lean, about eighty
  lines. The classic first example (McCarthy and Painter, 1967), and the one from which the
  words source, target and simulation become clear.
- Then the grown version: `x86-demo` compiles expressions to a real Linux executable with a
  theorem about the process; `exprc` does the same in Rattle. Read the two statements side
  by side.

## Proved passes and checked results

Draft: There are two ways to get a correct result out of an optimizer. You can prove the
optimizer. Or you can let it do as it pleases and check, each time, that what it produced
means the same as what it was given. This is the certificate of Chapter 1 once more. It suits
register allocation very well, since finding a good allocation is hard and checking one is
easy.

Plan:

- Where Rattle does which (its related work names the paper by Rideau and Leroy for the check
  of an allocation).
- What remains free: an unproved heuristic can make the program slow, and cannot make it
  wrong.

## A model of the machine

Plan:

- The x86-64 model with a Lean version that is executed against real or emulated processors,
  and an AnTT version that the theorem uses and that is assumed to be equivalent.
- Linux as part of the model: which kernel, which signals, which files must not be opened.
- What the model is known to miss. "Tested" is the right word, and the authors use it.

## What the theorem does not cover

Plan:

- The front end: source to MIR is trusted, and there the audit did find dozens of bugs. So the
  weakest link moved, from the back end to the front.
- Stack overflow counts as an ending. Foreign code voids the theorem.
- An emulator or Rosetta is one more piece that nobody proved (Appendix A).
- One figure with all steps from text to silicon, and for each: proved, checked, tested or
  hoped for.

## Precedents

Plan: CompCert, CakeML, seL4's binary validation, and what each covered. Half a page.

## Examples

| File | Harness mode | Shows |
|---|---|---|
| `code/lean/Book/Ch18/Compiler.lean` | lean | the small compiler and its theorem |
| `code/lean/Book/Ch18/Validate.lean` | lean | an untrusted pass with a proved checker |
| `x86-demo`, from the image | shell | an executable with a theorem |

> [!IMPORTANT]
> **Open questions.**
>
> - Check the Csmith figures against the paper (Yang, Chen, Eide and Regehr, PLDI 2011)
>   before the opening keeps them.
> - The forks have ports to arm64 (Appendix I). One of them calls its machine code "tested,
>   not proved". That is a good illustration of this chapter, if it can be quoted fairly.
> - Does `x86-demo` build in the workbench image (another Lean version, its own packages)?
