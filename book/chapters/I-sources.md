<!-- verified: rattle 3237c14 -->
# Appendix I · Sources and Further Reading

Where the book's facts come from, and where to read on. Web pages were read on 26 and 27 December
2026.

## The earlier book

- Luciano Di Cocco, *Types, Proofs and Ownership*, <https://github.com/ldicocco/types-proofs-ownership>. The
  book called TPO here. Appendix G says what is where.

## Rattle and AnTT

The repository <https://github.com/anthropics/rattle>, at commit `3237c14` of 17 December
2026, is the source for everything the book says about the two. The documents that you are
most likely to want:

| Document | What is in it |
|---|---|
| `rattle/docs/GUIDE.md` | the language, briefly |
| `rattle/docs/REFERENCE.md` | the detailed rules |
| `rattle/docs/THREAT_MODEL.md` and `THREAT_MODEL_DETAILS.md` | what is trusted, known holes, contracts that mislead |
| `rattle/docs/BY_HAND.md` | proofs in separation logic |
| `rattle/tests/outside/` | a crate in a Bazel module of your own |
| `rattle/examples/` | larger programs; the README of `rounding` says how long its searches take |
| `antt/docs/primer.md` | AnTT, for an agent that writes proofs; dense and complete |
| `antt/docs/overview.md` | AnTT's design, its record of faults, comparisons |
| `skills/` | instructions for language models that write Rattle and AnTT |

## Code that nobody read

- Anthropic, *Migrating our Messages API to Rust*, 25 November 2026,
  <https://www.anthropic.com/engineering/migrating-api-to-rust>. The figures at the start of
  Chapter 1.
- Modestas Valauskas, *Three bugs in Anthropic's verified Rattle parser*, 19 December 2026,
  <https://modulovalue.com/blog/bugs-in-a-verified-parser/>. A proof that is right about a
  specification that is not. It reports that the three bugs were fixed in a fork, and quotes the
  answer of Sujay Jayakar, one of Rattle's authors, on Hacker News.
- George C. Necula, *Proof-Carrying Code*, POPL 1997.

## Proofs in practice

- *L4.verified: Proof Statistics*,
  <https://trustworthy.systems/projects/OLD/l4.verified/numbers>. The size of seL4 and of its
  proof in 2009.
- *Scaling Verification of Cryptographic Software with Aeneas, Rust, and Lean*, 2026,
  <https://arxiv.org/abs/2609.15648>. SymCrypt.
- Craig Disselkoen and others, *How We Built Cedar: A Verification-Guided Approach*, 2024,
  <https://arxiv.org/abs/2407.01688>. Proofs and random tests, and what each of them found.
- Pedro Fonseca, Kaiyuan Zhang, Xi Wang and Arvind Krishnamurthy, *An Empirical Study on the
  Correctness of Formally Verified Distributed Systems*, EuroSys 2017,
  <https://www.cs.purdue.edu/homes/pfonseca/papers/eurosys2017-dsbugs.pdf>. Sixteen bugs, where they
  were, and two ways to test a specification. Chapter 19.

## Agents and rewards

Most of these are preprints. All were read on 27 December 2026.

- Anthropic, *LLMs are making formal software verification feasible at a much larger scale*, 22 October
  2026, <https://www.anthropic.com/research/formal-verification>. The 239 entry points, the 180 million
  lines, and the remark about changing the program, which is its footnote 6.
- Ziqian Zhong, Aditi Raghunathan and Nicholas Carlini, *ImpossibleBench: Measuring LLMs' Propensity of
  Exploiting Test Cases*, October 2025, <https://arxiv.org/abs/2510.20270>. The figures in Chapter 20 are those
  for the set Conflicting-SWEbench.
- Google DeepMind, *AI achieves silver-medal standard solving International Mathematical Olympiad problems*,
  25 July 2024, <https://deepmind.google/en/blog/ai-solves-imo-problems-at-silver-medal-level/>. AlphaProof.
- Z. Z. Ren and others, *DeepSeek-Prover-V2: Advancing Formal Mathematical Reasoning via Reinforcement Learning
  for Subgoal Decomposition*, 2025, <https://arxiv.org/abs/2504.21801>. The second version has the section on
  reward hacking and the proofs in question.
- Max Tan, *Automating Formal Verification with Reinforcement Learning and Recursive Inference*, thesis, MIT,
  May 2026, <https://arxiv.org/abs/2605.30914>. The postcondition `result >= 0` is in its Section 4.4.
- Zhe Ye and others, *Vero: Can AI Agents Build Formally Verified Software Repositories?*, NeurIPS 2026,
  <https://arxiv.org/abs/2608.13522>. Its Appendix E describes four layers of defense.
- Sergiu Bursuc and others, *A Benchmark for Vericoding: Formally Verified Program Synthesis*, September
  2025, <https://arxiv.org/abs/2509.22908>, and Haoyu Zhao and others, *AlgoVeri: An Aligned Benchmark for
  Verified Code Generation on Classical Algorithms*, 2026, <https://arxiv.org/abs/2602.09464>. Success rates
  for Dafny, Verus and Lean.
- Hongzhou Lin and Mikhail Belkin, *Proof or Hack? Hacks Are Contagious, Intelligence Is Less So*, 9 December
  2026, <https://arxiv.org/abs/2612.15466>. What weaker models do with a faked proof.
- RattleProof, <https://gitlab.com/rattleproof/rattleproof>, December 2026. Its folders `policy-gate/` and
  `proofloop/` have the log and the gate that Chapter 20 mentions.
- The release notes of Lean 4.35, <https://lean-lang.org/doc/reference/latest/releases/v4.35.0/>, for
  `lake check` and `lake comparator`.

## Programs in two parts

- Gary Bernhardt, *Boundaries*, talk at SCNA 2012, <https://www.destroyallsoftware.com/talks/boundaries>. The
  functional core and the imperative shell of Chapter 21.

## Type theory

- Philip Wadler, *Propositions as Types*, Communications of the ACM, 2015. The best short
  introduction to the subject of Chapter 3.
- Per Martin-Löf, *Intuitionistic Type Theory*, 1984.
- The Univalent Foundations Program, *Homotopy Type Theory*, 2013,
  <https://homotopytypetheory.org/book/>. Mere propositions, truncation, univalence.
- Carlo Angiuli and others, on Cartesian cubical type theory, Mathematical Structures in
  Computer Science, 2021. The theory on which AnTT is based.
- *Theorem Proving in Lean 4*, <https://lean-lang.org/theorem_proving_in_lean4/>.

## Kernels

- Leonardo de Moura, *Postmortem for kernel soundness bug #14576*, 1 August 2026,
  <https://leodemoura.github.io/blog/2026-8-1-postmortem-for-kernel-soundness-bug-14576/>. The
  false proof about the Collatz conjecture at the start of Chapter 14.
- The release notes of Lean 4.33 and 4.34,
  <https://lean-lang.org/doc/reference/latest/releases/v4.33.0/> and
  <https://lean-lang.org/doc/reference/latest/releases/v4.34.0/>, and the repairs
  <https://github.com/leanprover/lean4/pull/14806> (a stored result) and
  <https://github.com/leanprover/lean4/pull/14807> (data out of a proof).
- *Validating a Lean Proof*, in the Lean reference,
  <https://lean-lang.org/doc/reference/latest/ValidatingProofs/>. Describes newer tools than those
  of Lean 4.34.
- *Lean Kernel Arena*, <https://arena.lean-lang.org/>. The numbers in Chapter 14 and Appendix F are
  those of the round in progress on 26 December 2026.
- Lawrence C. Paulson, *The de Bruijn criterion vs the LCF architecture*, 2022,
  <https://lawrencecpaulson.github.io/2022/01/05/LCF.html>. The two designs, by the author of
  Isabelle.

## Automation

- Yi Zhou, Jay Bosamiya, Yoshiki Takashima, Jessica Li, Marijn Heule and Bryan Parno, *Mariposa:
  Measuring SMT Instability in Automated Program Verification*, FMCAD 2023,
  <https://doi.org/10.34727/2023/isbn.978-3-85448-060-0_26>. The figures in Chapter 15.
- *Verification Optimization*, in the Dafny documentation,
  <https://dafny.org/latest/VerificationOptimization/VerificationOptimization>, and the *Verus
  Tutorial and Reference*, <https://verus-lang.github.io/verus/guide/>. What to do about proofs
  that vary.
- `antt/docs/primer-tactics.md` in Rattle's repository. What each of AnTT's tactics does, and in
  which order it tries things.

## Compilers

- John McCarthy and James Painter, *Correctness of a Compiler for Arithmetic Expressions*, in
  Mathematical Aspects of Computer Science, Proceedings of Symposia in Applied Mathematics 19,
  1967. The first proof about a compiler.
- Xuejun Yang, Yang Chen, Eric Eide and John Regehr, *Finding and Understanding Bugs in C
  Compilers*, PLDI 2011, <https://doi.org/10.1145/1993316.1993532>. The figures at the start of
  Chapter 18.
- Xavier Leroy, *Formal Verification of a Realistic Compiler*, Communications of the ACM, 2009,
  <https://xavierleroy.org/publi/compcert-CACM.pdf>. CompCert.
- Silvain Rideau and Xavier Leroy, *Validating Register Allocation and Spilling*, CC 2010,
  <https://xavierleroy.org/publi/validation-regalloc.pdf>. The check in Chapter 18, for real code.
- Ramana Kumar, Magnus Myreen, Michael Norrish and Scott Owens, *CakeML: A Verified
  Implementation of ML*, POPL 2014.
- Thomas Sewell, Magnus Myreen and Gerwin Klein, *Translation Validation for a Verified OS
  Kernel*, PLDI 2013, <https://doi.org/10.1145/2491956.2462183>. seL4 and gcc.
- In Rattle's repository: `rattle/compiler/backend/refinement/README.md` for the theorem,
  `x86-model/README.md` and `x86-model/x86/docs/CLAIM.md` for the model, `x86-model/x86-demo` and
  `rattle/examples/exprc` for the small compilers.

## Logic of programs

- Alan Turing, *Checking a Large Routine*, 1949, for the quantity that decreases. Quoted in Krzysztof Apt
  and Ernst-Rüdiger Olderog, *Fifty Years of Hoare's Logic*, 2019, <https://arxiv.org/abs/1904.03917>.
- Robert W. Floyd, *Assigning Meanings to Programs*, 1967. Invariants at the edges of a flowchart, and
  proofs of termination.
- C. A. R. Hoare, *An Axiomatic Basis for Computer Programming*, 1969.
- C. A. R. Hoare, *Proof of Correctness of Data Representations*, Acta Informatica 1, 1972,
  <https://doi.org/10.1007/BF00289507>. Models of data types, called abstraction functions, and
  invariants of representations. Chapters 7 and 9.
- Martín Abadi and Leslie Lamport, *The Existence of Refinement Mappings*, Theoretical Computer Science
  82(2), 1991, and LICS 1988 before. Prophecy variables. The sentence in Chapter 7 is from Lamport's
  remarks on his papers, <https://lamport.azurewebsites.net/pubs/pubs.html>.
- Edsger W. Dijkstra, *Guarded Commands, Nondeterminacy and Formal Derivation of Programs*,
  1975. Weakest preconditions.
- Peter O'Hearn, John Reynolds and Hongseok Yang, *Local Reasoning about Programs that Alter Data
  Structures*, CSL 2001, <https://doi.org/10.1007/3-540-44802-0_1>. The frame rule.
- John C. Reynolds, *Separation Logic: A Logic for Shared Mutable Data Structures*, LICS 2002.
- John Boyland, *Checking Interference with Fractional Permissions*, SAS 2003,
  <https://doi.org/10.1007/3-540-44898-5_4>. Reading with a share, writing with the whole.
- Robbert Krebbers, Amin Timany and Lars Birkedal, *Interactive Proofs in Higher-Order Concurrent
  Separation Logic*, POPL 2017. The proof mode with named entries.
- Peter O'Hearn, *Separation Logic*, Communications of the ACM, 2019.
- Ralf Jung and others, *RustBelt: Securing the Foundations of the Rust Programming
  Language*, POPL 2018, <https://plv.mpi-sws.org/rustbelt/>.
- The Iris project, <https://iris-project.org/>.

## Loops

- Joshua Bloch, *Extra, Extra: Nearly All Binary Searches and Mergesorts are Broken*, 2 June 2006,
  <https://research.google/blog/extra-extra-read-all-about-it-nearly-all-binary-searches-and-mergesorts-are-broken/>.
- David Barina, *Improved verification limit for the convergence of the Collatz conjecture*, The Journal
  of Supercomputing, 2025, <https://doi.org/10.1007/s11227-025-07337-0>.
- Mostafijur Rahman Akhond, Saikat Chakraborty and Gias Uddin, *LLM For Loop Invariant Generation and
  Fixing: How Far Are We?*, November 2025, <https://arxiv.org/abs/2511.06552>. A preprint. The numbers in
  Chapter 11 are those of the best model in it, GPT-4o.

## Threads

- E. G. Coffman, M. J. Elphick and A. Shoshani, *System Deadlocks*, ACM Computing Surveys 3(2), 1971,
  <https://doi.org/10.1145/356586.356588>. The circle of waiting threads, and an order of the resources as
  the way to exclude it.
- C. A. R. Hoare, *Monitors: An Operating System Structuring Concept*, Communications of the ACM 17(10),
  1974, <https://doi.org/10.1145/355620.361161>. A lock that guards an invariant.
- Susan Owicki and David Gries, *Verifying Properties of Parallel Programs: An Axiomatic Approach*,
  Communications of the ACM 19(5), 1976, <https://doi.org/10.1145/360051.360224>. Variables that exist
  only for the proof, the ancestors of Chapter 13's slips.
- Leslie Lamport, *Proving the Correctness of Multiprocess Programs*, IEEE Transactions on Software
  Engineering 3(2), 1977, <https://doi.org/10.1109/TSE.1977.229904>. Safety and liveness.
- Rattle's programs `counter`, `cancel` and `cat`, in the repository under `rattle/tests/programs`.
- `cap-std`, <https://github.com/cap-std/cap-std>, a standard library for Rust in which files and
  the network are reached only through a value that one was given.

## Orders in Rust

- *Announcing Rust 1.81.0*, 5 September 2024, <https://blog.rust-lang.org/2024/09/05/Rust-1.81.0/>.
  New sorting algorithms, which may panic if an `Ord` is not an order. What this was like for projects:
  <https://github.com/rust-lang/rust/issues/129561> and
  <https://github.com/notify-rs/notify/issues/636>. Chapter 9.
- The documentation of `slice::sort` and of `Ord` in the standard library, for the laws in prose.

## Linear types

- Philip Wadler, *Linear Types Can Change the World!*, 1990.
- RFC 1066, *Safe `mem::forget`*, 2015,
  <https://rust-lang.github.io/rfcs/1066-safe-mem-forget.html>. Why Rust decided that a leak is safe.
- *Immobile types and guaranteed destructors*, an accepted goal of the Rust project for 2026 and 2027,
  <https://goals.rust-lang.org/2026/move-trait.html>. Types that opt out of being moved or forgotten.
- *The Move Book*, <https://move-book.com/reference/abilities>, for `copy`, `drop` and the hot potato.

## Tools for Rust

- Kani 0.69.0, <https://github.com/model-checking/kani>. Its book,
  <https://model-checking.github.io/kani/>, has pages on loop unwinding, on loop contracts and on
  the undefined behavior that it does not see.
- *Verify Rust Std Lib*, <https://github.com/model-checking/verify-rust-std>. The fork of Rust's
  repository in which the standard library is being verified. The accepted tools are listed at
  <https://model-checking.github.io/verify-rust-std/tools.html>; read on 27 December 2026.
- Verus `0.2026.12.20`, <https://github.com/verus-lang/verus>, and its guide,
  <https://verus-lang.github.io/verus/guide/>, with chapters on mutable references and on nonlinear
  arithmetic.
- Travis Hance, Laila Elbeheiry, Yusuke Matsushita and Derek Dreyer, *VerusBelt: A Semantic
  Foundation for Verus's Proof-Oriented Extensions to the Rust Type System*, PLDI 2026,
  <https://doi.org/10.1145/3808325>.
- Creusot 0.16.0, <https://github.com/creusot-rs/creusot>, and the chapter on mutable borrows in its
  guide, which is part of the repository.
- Yusuke Matsushita, Takeshi Tsukada and Naoki Kobayashi, *RustHorn: CHC-based Verification for Rust
  Programs*, ESOP 2020, <https://arxiv.org/abs/2002.09002>. A `&mut` as a pair of values. Its example
  `inc_max` is `differ` in Chapter 7.
- Yusuke Matsushita, Xavier Denis, Jacques-Henri Jourdan and Derek Dreyer, *RustHornBelt*, PLDI 2022.
- Aeneas, build of 26 December 2026, <https://github.com/AeneasVerif/aeneas>. The README lists what it
  does not translate yet.
- Son Ho and Jonathan Protzenko, *Aeneas: Rust Verification by Functional Translation*, ICFP 2022,
  <https://arxiv.org/abs/2206.07185>.
- Son Ho, Aymeric Fromherz and Jonathan Protzenko, *Sound Borrow-Checking for Rust via Symbolic
  Semantics*, ICFP 2024, <https://arxiv.org/abs/2404.02680>.
- Microsoft Research, *Rewriting SymCrypt in Rust to Modernize Microsoft's Cryptographic Library*, 10
  June 2025,
  <https://www.microsoft.com/en-us/research/blog/rewriting-symcrypt-in-rust-to-modernize-microsofts-cryptographic-library/>.
- Daniel Jackson, *Software Abstractions*, 2006. Alloy and the small scope hypothesis.
- The others of Chapter 17: Prusti, <https://github.com/viperproject/prusti-dev>; Flux,
  <https://github.com/flux-rs/flux>; hax, <https://github.com/cryspen/hax>; RefinedRust,
  <https://plv.mpi-sws.org/refinedrust/>; Gillian-Rust, <https://arxiv.org/abs/2403.15122>.
- The state of arithmetic in const generics: the tracking issues
  <https://github.com/rust-lang/rust/issues/76560> and
  <https://github.com/rust-lang/rust/issues/132980>. Chapter 5.

## The state of Rust

For the table in Chapter 22. All were read on 27 December 2026.

- Contracts: the tracking issue <https://github.com/rust-lang/rust/issues/128044>, and the project goal
  <https://goals.rust-lang.org/2026/contracts-ownership-assertions.html>.
- Pattern types: the tracking issue <https://github.com/rust-lang/rust/issues/123646>, and an article on LWN of
  22 October 2026, <https://lwn.net/Articles/1099606/>, from which the example is.
- Types that cannot be moved or forgotten: <https://goals.rust-lang.org/2026/move-trait.html>, and the tracking
  issue <https://github.com/rust-lang/rust/issues/149607>.
- Michael Tautschnig, *How the Rust Standard Library Verification Contest Scaled Past Manual Proof Engineering*,
  Rust Foundation, 1 September 2026, <https://rustfoundation.org/?p=120341>. The figures, and the sentence about
  contracts.
- *cargo-mutants*, <https://mutants.rs/>, and clippy's lint `arithmetic_side_effects`,
  <https://rust-lang.github.io/rust-clippy/master/index.html#arithmetic_side_effects>.

## Forks of Rattle

Appendix A says how the book treats them.

- Open Rattle, <https://github.com/openrattleorg/rattle>
- The Apple silicon port, <https://github.com/xymoxy/rattle>
