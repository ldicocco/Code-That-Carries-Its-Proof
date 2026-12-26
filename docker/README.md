# Docker images

| Image | Built with | Contains | Platform |
|---|---|---|---|
| `rattle-book/workbench` | `docker build --target workbench -t rattle-book/workbench docker` | AnTT and its libraries, Lean 4, Rust | native (arm64 and x86-64) |
| `rattle-book/bootstrap` | `docker/bootstrap.sh` | what builds the Rattle compiler from source | native, with x86-64 programs from stage 2 on |
| `rattle-book/rattle` | not written yet | the Rattle compiler, Bazel, Rattle's libraries | `linux/amd64` |

There are no prebuilt images and none are published. Every image is built from the sources
of the pinned commit (`RATTLE_REV` in the [`Dockerfile`](Dockerfile)). Appendix A of the
book explains the setup step by step; this page is for whoever maintains the images.

## Using the workbench

```sh
docker run --rm -it -v "$PWD:/book" -v rattle-book-antt-cache-native:/cache \
    -e ANTT_CACHE_DIR=/cache rattle-book/workbench
```

`tools/run_examples.py` starts it by itself when there is no `antt` on the `PATH`.

## Bootstrapping Rattle

```sh
MEMORY=24g CPUS=10 docker/bootstrap.sh    # runs the stages that are not done yet
docker/bootstrap.sh status                # which are done; works while the other runs
docker/bootstrap.sh shell                 # look around in the build volume
```

The work is in the volume `rattle-book-bootstrap`. To continue after an interruption, start
the script again. To begin anew, remove the volume. Rattle's authors give four to six hours
on 12 cores with 32 GiB. The result goes to `docker/dist/`, which git ignores.

## Facts to remember

- The versions of Rust in the `Dockerfile` and in `code/rust/rust-toolchain.toml` must be the
  same, down to the patch release. If they differ, cargo downloads the other toolchain at
  each start of a container.
- AnTT's verdicts are vouched for by its authors on x86-64 only. Check again with
  `tools/run_examples.py --kind antt antt-message --platform linux/amd64` before a release of
  the book.
- Rattle's executables need x86-64-v3. On Apple silicon that means Rosetta, and not QEMU.
- The build context has nothing in it (`.dockerignore`), so that no local file can get into
  an image. The `rattle` stage will need an exception for `dist/`.
