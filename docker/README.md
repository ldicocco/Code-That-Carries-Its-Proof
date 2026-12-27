# Docker images

| Image | Built with | Contains | Platform |
|---|---|---|---|
| `rattle-book/workbench` | `docker build --target workbench -t rattle-book/workbench docker` | AnTT and its libraries, Lean 4, Rust | native (arm64 and x86-64) |
| `rattle-book/verifiers` | `docker build --target verifiers -t rattle-book/verifiers docker` | Kani, Verus, Creusot, Aeneas; only for Chapters 17 and 22 | native (arm64 and x86-64) |
| `rattle-book/bootstrap` | `docker/bootstrap.sh` | what builds the Rattle compiler from source | native, with x86-64 programs from stage 2 on |

There are no prebuilt images and none are published. The Rattle compiler is built from the
sources of the pinned commit (`RATTLE_REV` in the [`Dockerfile`](Dockerfile)). Appendix A of the
book explains the setup step by step; this page is for whoever maintains the images.

## Using the workbench

```sh
docker run --rm -it -v "$PWD:/book" -v rattle-book-antt-cache-native:/cache \
    -e ANTT_CACHE_DIR=/cache rattle-book/workbench
```

`tools/run_examples.py` starts it by itself when there is no `antt` on the `PATH`.

## The verifiers

- The versions are arguments of the `Dockerfile`, with checksums for both processors. Aeneas
  publishes a build every night and may delete old ones.
- Creusot is compiled with opam. Its list of packages names `gitlab.inria.fr` for Why3, which turns
  automatic downloads away when it is busy. The image takes the same commit from AdaCore's copy.
- While something else needs the memory, build in a limited builder:
  `docker buildx create --name limited --driver docker-container --driver-opt memory=3g`, then
  `docker buildx build --builder limited --load …`.

## Bootstrapping Rattle

```sh
MEMORY=24g CPUS=10 docker/bootstrap.sh    # runs the stages that are not done yet
docker/bootstrap.sh status                # which are done; works while the other runs
docker/bootstrap.sh shell                 # look around in the build volume
```

The work is in the volume `rattle-book-bootstrap`. To continue after an interruption, start
the script again. To begin anew, remove the volume. Rattle's authors give four to six hours
on 12 cores with 32 GiB. On an M4 Pro with 12 GiB and ten processors it took 3 hours and 46
minutes. The result goes to `docker/dist/`, which git ignores.

## Using the compiler

```sh
docker/rattle.sh          # start the container `rattle-book-rattle`
docker/rattle.sh stop     # remove it
```

The container uses the image and the volume of the bootstrap, and the newest compiler that has been
finished there, from stage 2 on. It never writes to that volume. On the first start it checks
Rattle's logic and proves its library, which took six minutes on an M4 Pro with eight processors and
10 GB, and keeps the result in the volume `rattle-book-rattle`. `CPUS` and `MEMORY` change these limits;
with less memory the proofs of `core` and `std` run on fewer threads. When the book's AnTT library
changes, the logic step is repeated once.

[`code/rattle/check.sh`](../code/rattle/check.sh) runs the compiler's steps on one crate. The
harness calls it (`tools/run_examples.py --kind rattle`), and skips these cases if the container
does not run.

## Facts to remember

- The versions of Rust in the `Dockerfile` and in `code/rust/rust-toolchain.toml` must be the
  same, down to the patch release. If they differ, cargo downloads the other toolchain at
  each start of a container.
- AnTT's verdicts are vouched for by its authors on x86-64 only. Check again with
  `tools/run_examples.py --kind antt antt-message --platform linux/amd64` before a release of
  the book.
- Rattle's executables need x86-64-v3. On Apple silicon that means Rosetta, and not QEMU.
- The build context has nothing in it (`.dockerignore`), so that no local file can get into
  an image.
