#!/bin/bash
# Chapter 18: Rattle's small verified compiler (x86-model/x86-demo), written in Lean.
#
# Builds it, compiles one expression, takes the file apart and runs it. The results are
# compared with session.txt and bytes.txt, or written there with --bless.
#
#     RATTLE=/path/to/rattle code/x86-demo/run.sh [--bless]
#
# RATTLE is a checkout at the pinned commit. The build writes only to a copy of it. It needs
# elan, which fetches Lean 4.33.1 (about 560 MB), Docker, and GNU objdump for x86-64.

set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
: "${RATTLE:?set it to a checkout of the rattle repository}"
work=${WORK:-$(mktemp -d)}
objdump=$(command -v x86_64-linux-gnu-objdump || command -v objdump)

[ -d "$work/x86-model" ] || cp -R "$RATTLE/x86-model" "$work/"
(cd "$work/x86-model/x86-demo" && lake build)

out=$(mktemp -d)
"$work/x86-model/x86-demo/.lake/build/bin/compile" 1 2 add 7 mul neg > "$out/program"
chmod +x "$out/program"

{
  echo '$ compile 1 2 add 7 mul neg > program'
  echo '$ wc -c < program'
  wc -c < "$out/program" | tr -d ' '
  echo '$ ./program'
  docker run --rm --platform linux/amd64 -v "$out:/demo:ro" debian:trixie-slim /demo/program
} > "$out/session.txt"

# The code begins behind the ELF header and two program headers, at 0x4000b0.
"$objdump" -D -b binary -m i386:x86-64 -M intel --adjust-vma=0x400000 \
  --start-address=0x4000b0 "$out/program" |
  sed -n 's/^  \(4[0-9a-f]*:\)\t/\1  /p' | expand -t 34 > "$out/bytes.txt"

for name in session.txt bytes.txt; do
  if [ "${1:-}" = --bless ]; then cp "$out/$name" "$here/$name"; else diff "$here/$name" "$out/$name"; fi
done
echo "ok"
