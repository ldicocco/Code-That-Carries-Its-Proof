# syntax=docker/dockerfile:1
#
# The two images of the book. See docker/README.md.
#
#   workbench   AnTT, Lean 4 and Rust. Builds natively on arm64 and on amd64.
#   rattle      The workbench's AnTT plus the Rattle compiler and Bazel. amd64 only:
#               on Apple silicon it runs under Rosetta.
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
