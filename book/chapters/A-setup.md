<!-- verified: rattle 3237c14 -->
# Appendix A · Setting Up

The book's code needs four toolchains: AnTT, Lean, Rust and Rattle. The first three run
natively on almost any machine. Chapters 17 and 22 add verifiers for Rust. Rattle is a compiler for
x86-64 Linux that has to be built from source. This appendix gives you Docker images, so that you can
run everything on any computer that has Docker, including a Mac with Apple silicon.

All of it has been run on one machine, a Mac with an Apple M4 Pro, and the times are from there
unless we say otherwise. What is compiled for x86-64 ran on it under Rosetta. GitHub's machines have
x86-64 processors. The Rust and the Lean examples run there after every change. The AnTT proofs and
the verifiers ran there on 27 December 2026. Rattle has not been tried on such a computer yet.

## What you need for which chapter

| You want to run | You need | Where it runs |
|---|---|---|
| Rust examples | Rust 1.100 | anywhere |
| Lean files | Lean 4.34.1, no Mathlib | anywhere |
| AnTT proofs | the `workbench` image, or AnTT built from source | natively on arm64 and x86-64 |
| Kani, Verus, Creusot and Aeneas | the `verifiers` image, for Chapter 17 and one example of Chapter 22 | natively on arm64 and x86-64 |
| Rattle crates | the compiler, bootstrapped once with `docker/bootstrap.sh` | x86-64 Linux; on Apple silicon under Rosetta |

If you only want to read and to try the proofs, build `workbench` and skip the rest of
this appendix. Chapters 1, 3 and 4, and the AnTT and Lean parts of all others, need nothing
else.

## The `workbench` image

It contains AnTT and its libraries, Lean 4 and Rust. Everything in it is compiled for your
processor. From the root of the repository:

```sh
docker build --target workbench -t rattle-book/workbench docker
docker run --rm -it -v "$PWD:/book" -v rattle-book-antt-cache-native:/cache \
    -e ANTT_CACHE_DIR=/cache rattle-book/workbench
```

The build compiles AnTT from source, because there are no binaries to download. On a
14-core Apple M4 Pro that takes 12 minutes, most of it in one last step on a single thread,
and AnTT's documentation asks for 9 GiB of memory. Give Docker's virtual machine at least
12 GiB (Docker Desktop: Settings, Resources). The two volumes are the repository itself and
a cache for checked proofs, without which AnTT checks its standard library again each time.

Inside the container, try the book's proofs:

```sh
cd /book/code/antt && antt check src
cd /book/code/lean && lake build
```

From outside, the harness runs all of it. It uses your own `antt`, `lake` and `cargo` if
they are installed, and starts the image for AnTT if they are not:

```sh
python3 tools/run_examples.py --only ch03
```

### What arm64 means for the verdicts

AnTT's authors vouch for its verdicts on x86-64 Linux builds only, and say that other
builds "have had no more than trial runs". For learning, this hardly matters. For a verdict
that you want to rely on, check the same files again with an x86-64 build. On a Mac you can
do that in the same way, under emulation:

```sh
docker build --platform linux/amd64 --target workbench -t rattle-book/workbench:amd64 docker
python3 tools/run_examples.py --kind antt antt-message --platform linux/amd64
```

The compiler is emulated here too, but under Rosetta that cost nothing that we could notice: AnTT took 12
minutes again. With this image all proofs of the book were accepted, by both kernels, and each file that must
be refused was refused with the same message as in the native one. It is still the same Mac below, and
Rosetta between the program and the processor.

So we ran the same 28 checks on a computer that has an x86-64 processor, one of GitHub's, at commit
`7aa523b` of this book's repository. The image took 18 minutes to build there, and all 28 passed,
both kernels and the messages included. In a copy of the repository on GitHub you can repeat this:
start the workflow `CI` by hand and switch on the option that builds AnTT from source.

### Rattle's demo compiler

One listing of Chapter 18 comes from a program in Rattle's repository, a small verified
compiler that is written in Lean. The harness does not build it, since it needs another
version of Lean and some minutes. This script does, and compares what it prints with the book:

```sh
RATTLE=/path/to/rattle code/x86-demo/run.sh
```

## The `verifiers` image

Chapter 17 runs one function through Kani, Verus, Creusot and Aeneas, and Chapter 22 uses Kani once more. Each of them brings its own
version of Rust, Creusot brings OCaml and four solvers, and Aeneas its own Lean with a part of
Mathlib. In an image of their own they get in nobody's way:

```sh
docker build --target verifiers -t rattle-book/verifiers docker
python3 tools/run_examples.py --kind verifier
```

Creusot has no binaries and is compiled, together with its solvers, and so is Aeneas's library. On
the M4 Pro with four of its processors that took 37 minutes, and 3 GB of memory are enough. The
image occupies 20 GB. If you are here for the rest of the book, you can do without it.

On GitHub's x86-64 machine the image took 18 minutes, and at commit `3b14fa1` of this book's
repository all 15 cases were accepted or refused as they should be. One output is not the same
there: Kani finds another counterexample for `naive_into`, as Chapter 17 says. The harness accepts
other values on x86-64 and compares the rest. In a copy of the repository on GitHub you can repeat
this as well, with the option of the workflow `CI` that builds the four tools.

By hand you use the script that the harness uses. It copies the example to a temporary folder,
runs the tool, and leaves out what differs from run to run:

```sh
docker run --rm -it -v "$PWD:/book" rattle-book/verifiers
cd /book/code/verifiers
./check.sh kani split_into_is_fair
./check.sh kani after discount           # Chapter 22
./check.sh verus split.rs
./check.sh creusot src/lib.rs
./check.sh aeneas SplitFair.lean
```

If you want only one of the tools on your own machine, take Kani or Verus. `cargo install --locked
kani-verifier` and `cargo kani setup` are all that Kani needs, on Linux and on a Mac. Verus is a
folder to unpack. Aeneas publishes binaries as well, and Creusot has to be compiled.

## The Rattle compiler

Rattle's source has no prebuilt compiler to go with it, and the compiler is written in
Rattle. It is therefore built in stages, starting from AnTT, which can run programs as well
as check proofs:

| Stage | Built by | Result |
|---|---|---|
| 0 | Cargo | AnTT |
| 1 | AnTT | a slow compiler without the prover |
| 2 | stage 1 | the whole compiler |
| 3 | stage 2 | a development build, fast enough to optimize the next |
| 4 | stage 3 | an optimized build |
| 5 | stage 4 | another one, which must equal stage 4 byte for byte |

Rattle's own script does this in one go. Its authors give four to six hours on 12 cores
with 32 GiB of memory. The book's `docker/bootstrap.sh` runs the same steps in a container,
with three differences. It can be interrupted and continued, because the work lies in a
Docker volume and each stage leaves a stamp. It keeps to a limit on memory and processors.
On arm64, stage 1 uses a native AnTT, and the later stages, which are x86-64 programs, run
under Rosetta:

```sh
MEMORY=24g docker/bootstrap.sh         # run the stages that are not done
docker/bootstrap.sh status             # which ones are done, and how long they took
```

`MEMORY` must fit into Docker's virtual machine. With less than 32 GiB, fewer jobs run at
once and it takes longer. On the M4 Pro, 12 GiB and ten processors were enough. It took 3 hours and
46 minutes, of which stage 1 alone took 174 minutes and stage 2 another 38. The last three stages are
compiled by Rattle itself and took 14 minutes together, and stages 4 and 5 were equal.

> [!IMPORTANT]
> On a Mac, switch on "Use Rosetta for x86_64/amd64 emulation on Apple Silicon" in Docker
> Desktop's settings. Rattle's executables need the x86-64-v3 instructions (AVX2 among
> them), which Docker's other emulator does not offer in every version. This command shows
> what your setup has; look for "x86-64-v3 (supported, searched)":
>
> ```sh
> docker run --rm --platform linux/amd64 debian:trixie-slim \
>     /lib64/ld-linux-x86-64.so.2 --help
> ```

When the bootstrap has finished, start a container that uses its result:

```sh
docker/rattle.sh                                   # about 7 minutes the first time
python3 tools/run_examples.py --kind rattle        # all of the book's crates
```

The first start checks Rattle's logic, and the contracts and proofs of its library, and keeps the
result in a volume. That took six minutes with eight processors and 10 GB of memory. Later starts take
a second. By hand you use the script that the harness uses:

```sh
docker exec -it rattle-book-rattle bash
cd /book/code/rattle
./check.sh verify ch02_max               # prove a program, certify its bytes, run it
./check.sh prove ch16_split              # only the theorem and types of this crate
./check.sh goals ch16_split              # every goal, before any proof
./check.sh left ch16_split               # what the default tactic leaves open
./check.sh run ch16_bill                 # compile without proofs, and run
./check.sh verify ch21_day               # this program reads the crate's input.txt
```

`prove` takes the contracts of the crates below for granted. `verify` also needs their theorems, joins
all of them, and refuses if one is missing.

Two more scripts lie beside it. `gate.sh` is the gate of Chapter 20, which compares a delivery with a
statement that it must not change. `mutants.sh ch21_till` puts the ten mistakes of Chapter 21 into the till,
one after the other, and says which of them the proof notices.

To try something of your own, copy a crate, for example `ch02_max`, to a folder beside it, and change
the name in its `BUILD.bazel`. A binary has its root in `src/main.rt` or `src/main.rs`, and a library in
`src/lib.rt`.

### With Rattle's own build

`check.sh` runs the steps of Rattle's build one by one, because then you can look at each. Rattle's
authors warn that steps run by hand may trust files that are out of date (Appendix F). Our script
deletes what an earlier run has left before it repeats a step. Bazel, which Rattle uses, keeps track of
that by itself, and a verdict that has to count should come from there. `code/rattle` is a Bazel module
for this purpose:

```sh
cd code/rattle
bazel build --override_module=rattle=/path/to/rattle/rattle //ch02_max
bazel-bin/ch02_max/ch02_max; echo $?
```

The compiler is expected where Rattle's own bootstrap puts it, in `build/rattle` of that folder. The
book's containers have no Bazel. Install version 9.3.1, which `code/rattle/.bazelversion` names.

We have built all crates of Chapter 2 in this way, on the M4 Pro and with 9 GB of memory. The first
build took 13 minutes without the downloads, nearly all of it for the proofs of the library. The
seven programs were accepted and the seven wrong ones refused, as with the script. The executable of
`ch02_max` is even the same, byte for byte. Those that print are not. Bazel also hands the last step
the code of the library's functions, as hints for the optimizer, and our script leaves them out. Both
versions have their verdict.

The crates that split a sum fairly, in Chapters 9, 11, 16, 20 and 21, use the book's AnTT library, which is
not declared for Bazel. For them `check.sh` is the only way here.

## Without Docker

- **Rust and Lean** install with `rustup` and `elan`, as in TPO, Appendix A. The files
  `rust-toolchain.toml` and `lean-toolchain` choose the versions.
- **AnTT** builds with Cargo on Linux and on macOS: `cargo build --release -p antt` in the
  folder `antt` of Rattle's repository. Its authors call the macOS build untested, and it
  has no cache there, so every check starts from nothing. The book's project files expect
  the libraries under `/opt/antt`; make that a link to the folder `antt`.
- **Rattle** needs x86-64 Linux with AVX2. Follow "Building from source" in `rattle/README.md`.

## Forks and other builds

Rattle's repository has had a single commit, on 17 December 2026, and its authors do not
maintain it. Several forks do. Those that we found on 26 December 2026 include Open Rattle
(`openrattleorg/rattle`), which describes itself as the most actively maintained one, and
`xymoxy/rattle`, a port to Apple silicon with binaries to download, which says of itself
that its ARM64 machine code "is tested, not proved". None of them is affiliated with
Anthropic. The book uses the original at commit `3237c14`, so that what it says can be
checked. `docker/Dockerfile` has the whole number, and the version of everything else. If you use a fork, expect messages and library names to differ.

A binary that somebody else built is a program that you run on trust. Prefer to build from
source, or run it in a container that has no access to your files.

## An editor

There is a language server, `antt lsp`, and a TextMate grammar in Rattle's
`antt/editors/`. There is no input method. In Visual Studio Code the Lean extension's
abbreviations (`\to`, `\bn`, `\==`) can be enabled for further languages, and they cover
nearly every symbol. Of AnTT's own symbols, these are the ones that you will miss:

| Symbol | Code point | Used for |
|---|---|---|
| `◌` | U+25CC | argument places in operator names |
| `∷` | U+2237 | list constructor |
| `⦃ ⦄` | U+2983, U+2984 | instance arguments |
| `𝓁` | U+1D4C1 | the level that Rattle's proofs pass along |
| `ℓ` | U+2113 | the customary name of a level |
| `𝕀` | U+1D540 | the interval |

## When something fails

- **`antt: ... needs the extension nat`**: the file is not below a project file that lists
  `"native-extensions": ["nat"]`.
- **A module is not part of a library**: `src/Lib.antt` has no `mod` line for it.
- **The bootstrap stops with "Killed"**: a job ran out of memory. Raise `MEMORY`, or set
  `JOBS=1`, and start it again. It continues with the stage that failed.
- **`goals that proofs/ doesn't answer`**: the crate has no proof and no default tactic. The message
  prints the line that is missing (Chapter 2).
- **`may do any IO`**: mark the function `#[unconfined]`. `run` does not ask for that, `verify` does.
- **`Illegal instruction`**: either the program panicked, since Rattle's panics end with that
  signal, or the emulator lacks an instruction. The command in the box above tells which.
