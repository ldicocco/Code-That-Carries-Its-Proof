#!/bin/bash
# Starts a container with the newest Rattle compiler that docker/bootstrap.sh has finished,
# from stage 2 on, and checks what the book's crates need: Rattle's logic and its library.
# code/rattle/check.sh runs there.
#
#   docker/rattle.sh          start it, and prepare it (about 7 minutes the first time)
#   docker/rattle.sh stop     remove it; the volume `rattle-book-rattle` keeps what was checked
#
# It reads the bootstrap's volume and never writes to it, so both can run at the same time.
# If memory gets scarce, Linux ends a process of this container first.

set -euo pipefail
cd "$(dirname "$0")/.."

NAME=rattle-book-rattle
case ${1:-start} in
  start)
    docker rm --force $NAME > /dev/null 2>&1 || true
    docker run --detach --init --name $NAME --oom-score-adj 900 --cpus "${CPUS:-8}" --env "THREADS=${CPUS:-8}" \
      --memory "${MEMORY:-10g}" --memory-swap "${MEMORY:-10g}" \
      --volume "${VOLUME:-rattle-book-bootstrap}:/work:ro" --volume $NAME:/cache \
      --volume "$PWD:/book:ro" rattle-book/bootstrap sleep infinity > /dev/null
    docker exec $NAME /book/code/rattle/check.sh library ;;
  stop) docker rm --force $NAME > /dev/null ;;
  *) echo "usage: $0 [start | stop]" >&2; exit 2 ;;
esac
