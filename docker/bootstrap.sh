#!/bin/bash
# Bootstraps the Rattle compiler from source. docker/rattle.sh then starts a container with it.
#
#   docker/bootstrap.sh            run every stage that is not done yet
#   docker/bootstrap.sh status     say which stages are done
#   docker/bootstrap.sh shell      a shell in the build container
#
# Rattle has no prebuilt release. Its own bootstrap.sh does all of this in one go, on
# x86-64 Linux with 32 GiB of memory. This script runs the same steps, from the same
# bootstrap/steps.sh, with three differences:
#
#   * It is resumable: the work is in a Docker volume, and each stage leaves a stamp.
#   * It has a ceiling: MEMORY and CPUS bound the container, so that nothing else in
#     Docker's virtual machine is starved.
#   * On arm64, stage 1 uses an AnTT that is compiled for arm64. Stages 2 to 5 are x86-64
#     executables, which Docker Desktop runs under Rosetta.
#
# Like the original, it ends by comparing stages 4 and 5 byte for byte.

set -euo pipefail
cd "$(dirname "$0")"

MEMORY=${MEMORY:-12g}
CPUS=${CPUS:-$(($(docker info --format '{{.NCPU}}') - 4))}
VOLUME=${VOLUME:-rattle-book-bootstrap}
OUT=$PWD/dist
IMAGE=rattle-book/bootstrap

docker build --quiet --target bootstrap -t $IMAGE . > /dev/null

mkdir -p "$OUT"
case ${1:-all} in
  shell) docker run --rm -it --volume "$VOLUME:/work" $IMAGE bash ;;
  status)
    docker run --rm --volume "$VOLUME:/work" --volume "$PWD/bootstrap-stages.sh:/stages.sh:ro" \
      --volume "$OUT:/out" $IMAGE bash /stages.sh status ;;
  all)
    docker run --rm --name rattle-book-bootstrap \
      --memory "$MEMORY" --memory-swap "$MEMORY" --cpuset-cpus "0-$((CPUS - 1))" \
      --volume "$VOLUME:/work" --volume "$PWD/bootstrap-stages.sh:/stages.sh:ro" \
      --volume "$OUT:/out" $IMAGE bash /stages.sh all ;;
  *) echo "usage: $0 [all | status | shell]" >&2; exit 2 ;;
esac
