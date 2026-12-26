# syntax=docker/dockerfile:1
#
# The images of the book. See docker/README.md.
#
#   workbench   AnTT, Lean 4 and Rust. Builds natively on arm64 and on amd64.
#   verifiers   Kani, Verus, Creusot and Aeneas, for Chapter 17. Both platforms, too.
#   bootstrap   What builds the Rattle compiler from source, and then runs it. Rattle's
#               programs are x86-64; on Apple silicon they run under Rosetta.
#
# Everything is pinned. RATTLE_REV is the only release that Rattle has.

ARG DEBIAN=trixie
ARG RATTLE_REV=3237c1496bb7566637d2bacf51c67d8c984d4e56

# ---------------------------------------------------------------- AnTT's sources
FROM debian:${DEBIAN}-slim AS antt-source
ARG RATTLE_REV
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates git \
    && rm -rf /var/lib/apt/lists/*
# Mathlib's translation (387 MB) and the test fixtures stay out.
RUN git clone --quiet --filter=blob:none --no-checkout https://github.com/anthropics/rattle /src \
    && cd /src \
    && git sparse-checkout set antt/crates antt/kernels antt/lib antt/port \
        antt/third_party antt/tools antt/docs antt/editors skills \
    && git checkout --quiet ${RATTLE_REV}

# ---------------------------------------------------------------- AnTT, compiled
FROM rust:1.100.1-${DEBIAN} AS antt-build
COPY --from=antt-source /src /src
WORKDIR /src/antt
# rust-toolchain.toml pins the nightly that AnTT was tested on; rustup fetches it.
RUN rustup show active-toolchain || rustup toolchain install
RUN cargo build --release -p antt -p antt-core \
    && install -D -t /out/bin target/release/antt target/release/antt-core
# lib/ and port/ are full of links into third_party/, so follow them.
RUN mkdir -p /out/antt && cp -rL lib port /out/antt/ && cp -r docs LICENSE NOTICE.md /out/antt/

# ---------------------------------------------------------------- the whole checkout
FROM antt-source AS source
RUN cd /src && git sparse-checkout set --no-cone '/*' '!/antt/mathlib/' '!/antt/fixtures/'

# ---------------------------------------------------------------- the bootstrap
# Used by bootstrap.sh, which runs it with a volume at /work.
FROM antt-build AS bootstrap
RUN apt-get update && apt-get install -y --no-install-recommends \
        bsdextrautils file gawk procps rsync xxd \
    && rm -rf /var/lib/apt/lists/* \
    && rustup target add x86_64-unknown-linux-musl \
    && install -t /usr/local/bin /out/bin/antt
COPY --from=source /src /src
WORKDIR /work

# ---------------------------------------------------------------- the light image
FROM rust:1.100.1-slim-${DEBIAN} AS workbench
ARG LEAN_VERSION=v4.34.1
RUN apt-get update && apt-get install -y --no-install-recommends \
        ca-certificates curl git python3 zstd \
    && rm -rf /var/lib/apt/lists/*
# The components of code/rust/rust-toolchain.toml, so that cargo downloads nothing here.
RUN rustup component add clippy rustfmt rust-src
ENV ELAN_HOME=/opt/elan
ENV PATH=/opt/elan/bin:$PATH
RUN curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
        | sh -s -- -y --no-modify-path --default-toolchain leanprover/lean4:${LEAN_VERSION} \
    && lean --version
COPY --from=antt-build /out/bin/ /usr/local/bin/
COPY --from=antt-build /out/antt /opt/antt
ENV ANTT_HOME=/opt/antt
WORKDIR /book
CMD ["bash"]

# ---------------------------------------------------------------- Chapter 17's verifiers
# Four tools with four toolchains of Rust, and a Lean of its own for Aeneas. Large, and only
# Chapter 17 needs it. The checksums are those that GitHub shows for the release files.
FROM rust:1.100.1-slim-${DEBIAN} AS verifiers
ARG TARGETARCH
RUN apt-get update && apt-get install -y --no-install-recommends \
        autoconf automake build-essential bzip2 ca-certificates curl git graphviz \
        libflint-dev libgmp-dev libmpfr-dev m4 opam patch pkg-config rsync unzip zlib1g-dev \
    && rm -rf /var/lib/apt/lists/*
# fetch URL SHA256 FILE
RUN printf '%s\n' '#!/bin/sh' 'set -e' 'curl -sSfL -o "$3" "$1"' \
        'echo "$2  $3" | sha256sum --check --quiet' > /usr/local/bin/fetch \
    && chmod +x /usr/local/bin/fetch

ARG KANI=0.69.0
RUN case $TARGETARCH in \
        arm64) triple=aarch64-unknown-linux-gnu \
               sum=dbf9545e7a4d9c0daeb0e66ac095c3d9dd42aeb89acb976ccf942d41ea6925ec ;; \
        amd64) triple=x86_64-unknown-linux-gnu \
               sum=1e1085ea784c153027bc0160b37fc530efbebad31751158f2a8063684de23e35 ;; \
    esac \
    && fetch https://github.com/model-checking/kani/releases/download/kani-$KANI/kani-$KANI-$triple.tar.gz \
        $sum /tmp/kani.tar.gz \
    && cargo install --locked --version $KANI kani-verifier \
    && cargo kani setup --use-local-bundle /tmp/kani.tar.gz \
    && rm -r /tmp/kani.tar.gz /usr/local/cargo/registry

ARG VERUS=0.2026.12.20.7c69201
RUN case $TARGETARCH in \
        arm64) name=arm64-linux \
               sum=56a7e8e065e86b8fb0532f5543c7290061f8c86b0788d15df8b6a8b1f22bb8aa ;; \
        amd64) name=x86-linux \
               sum=eadaef1792343e7bb8c220d63411d228d898085f5a66bca79e15754cf443b365 ;; \
    esac \
    && fetch https://github.com/verus-lang/verus/releases/download/release/$VERUS/verus-$VERUS-$name.zip \
        $sum /tmp/verus.zip \
    && unzip -q /tmp/verus.zip -d /tmp && mv /tmp/verus-$name /opt/verus && rm /tmp/verus.zip
ENV PATH=/opt/verus:$PATH

# Aeneas publishes a build every night and may delete old ones. If this one is gone, take a
# later one, change both checksums, and expect small changes in code/verifiers/aeneas/.
ARG AENEAS=nightly-2026.12.26-b8ec57b
ENV ELAN_HOME=/opt/elan AENEAS_LEAN=/opt/aeneas/backends/lean PATH=/opt/aeneas:/opt/elan/bin:$PATH
RUN case $TARGETARCH in \
        arm64) name=linux-aarch64 \
               sum=53c78b202e5a542f3876c3de6fd9b0b7a8a107a8f325c553bc44551b5a0b40f0 ;; \
        amd64) name=linux-x86_64 \
               sum=7e66d524375d1f2e6fa2a577891bd81bbdb009dae04f8397f44aa30267858655 ;; \
    esac \
    && fetch https://github.com/AeneasVerif/aeneas/releases/download/$AENEAS/aeneas-$name.tar.gz \
        $sum /tmp/aeneas.tar.gz \
    && mkdir /opt/aeneas && tar -xzf /tmp/aeneas.tar.gz -C /opt/aeneas && rm /tmp/aeneas.tar.gz \
    && rustup toolchain install nightly-2026-11-25 --profile minimal \
        -c rustc-dev -c llvm-tools -c rust-src
# Its Lean library stands on Mathlib. Fetching the modules that it imports, and what those
# import, takes 1,520 files instead of 9,229.
RUN curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
        | sh -s -- -y --no-modify-path --default-toolchain none \
    && cd $AENEAS_LEAN \
    && lake exe cache get $(grep -rhoE '^(public )?(meta )?import Mathlib\.\S+' \
        --include='*.lean' --exclude-dir=.lake . | sed 's/.*import //' | sort -u) \
    && CI=1 lake build Aeneas \
    && rm -rf /root/.cache/mathlib

# Creusot has no binaries. INSTALL compiles OCaml, Why3 and two provers with opam, and then
# Creusot itself. Two changes to the list of packages: Why3 comes from AdaCore's copy on
# GitHub, the same commit, because gitlab.inria.fr turns automatic downloads away when it is
# busy; and Why3's graphical program is left out.
ARG CREUSOT=bd2a1c60706e73bbf0ab720f2399467d5d22ec8c
ENV OPAMROOTISOK=1 OPAMYES=1
RUN git clone --quiet https://github.com/creusot-rs/creusot /opt/creusot \
    && cd /opt/creusot && git checkout --quiet $CREUSOT \
    && sed -i 's#git+https://gitlab.inria.fr/why3/why3.git#git+https://github.com/AdaCore/why3.git#; /why3-ide/d' \
        creusot-deps.opam \
    && opam init --bare --disable-sandboxing --no-setup \
    && ./INSTALL \
    && rm -rf target && opam clean --all-switches --download-cache --repo-cache --logs
# A first proof downloads and compiles Creusot's library. check.sh copies the result. CVC4,
# which a new project asks for, is missing on arm64.
RUN cd /opt && cargo creusot new warm && cd warm \
    && sed -i 's/ "cvc4",//; /"cvc4@"/d' why3find.json && cargo creusot
WORKDIR /book
CMD ["bash"]
