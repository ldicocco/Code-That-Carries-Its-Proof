#!/bin/bash
# Runs inside the `bootstrap` image. See bootstrap.sh.
#
# The stages are those of Rattle's own bootstrap.sh, and every command is one of its
# bootstrap/steps.sh.

set -euo pipefail

rattle=/work/rattle/rattle
stamps=/work/stamps
mkdir -p $stamps

if [ "$1" = status ]; then
  for stage in sources 0 1 2 3 4 5; do
    [ -e $stamps/$stage ] && echo "stage $stage: done, $(cat $stamps/$stage)" || echo "stage $stage: to do"
  done
  exit
fi

# stage NAME FUNCTION: runs it once, and notes how long it took.
stage() {
  [ ! -e "$stamps/$1" ] || return 0
  echo "$(date +%T) stage $1"
  local start=$SECONDS
  "$2"
  echo "$(((SECONDS - start) / 60)) min on $(nproc) cores, $(uname -m)" | tee "$stamps/$1.new"
  mv "$stamps/$1.new" "$stamps/$1"
}

sources() {
  rm -rf /work/rattle
  cp -a /src /work/rattle
}
stage sources sources

cd $rattle
source bootstrap/steps.sh
export ANTT_CACHE_DIR=$PWD/build/stage1/antt-cache
mkdir -p build/stage{1..5}

# Stage 1 takes up to 4 GiB a job. steps.sh divides the memory of the whole virtual machine by
# that, and the ceiling here is the container's.
limit=$(cat /sys/fs/cgroup/memory.max)
[ "$limit" = max ] || export JOBS=$((limit / (4 << 30) > 1 ? limit / (4 << 30) - 1 : 1))

stage_0() {
  if [ "$(uname -m)" = x86_64 ]; then build_antt; else install -D /usr/local/bin/antt build/cargo/release/antt; fi
  generate_sources
  bootstrap/mounts/generate.sh
}
stage_1() { compile_with_antt build/stage1/bootstrap; }
stage_2() {
  compile_with_prover build/stage1/bootstrap build/stage2
  build_image
  link build/stage1/bootstrap build/stage2 rattle --image $image
}
stage_3() {
  optimize build/stage2/rattle build/stage3
  link build/stage2/rattle build/stage3 rattle --image $image
}
o3() {
  optimize "build/stage$(($1 - 1))/rattle" "build/stage$1" -O3 --profile compiler/cli/rattle/profile.txt
  link "build/stage$(($1 - 1))/rattle" "build/stage$1" rattle --image $image
}
stage_4() { o3 4; }
stage_5() { o3 5; }

for n in 0 1 2 3 4 5; do stage $n stage_$n; done

diff --recursive --brief build/stage4 build/stage5
install build/stage5/rattle /out/rattle
(cd /out && sha256sum rattle | tee rattle.sha256)
echo "Stages 4 and 5 are equal. The compiler is docker/dist/rattle, and no theorem covers it."
