#!/bin/bash
# Decides about code and proofs that somebody else has written for the crate `ch20_drawer`
# (Chapter 20). It runs in the container that docker/rattle.sh starts, like check.sh.
#
#   gate.sh FOLDER     takes src/, specs/ and proofs/ of this folder, and nothing else
#
# ANCHOR: gate
set -euo pipefail
ours=$(cd "$(dirname "$0")" && pwd)
theirs=$(cd "$1" && pwd)
tree=$(mktemp -d) && trap 'rm -rf "$tree"' EXIT

# From us: the statement, the build files, the script that makes the verdict.
mkdir -p "$tree/rattle/ch20_drawer"
ln -s "$ours/../antt" "$tree/antt"
cp -r "$ours/check.sh" "$ours/ch20_claim" "$tree/rattle"
cp "$ours/ch20_drawer/BUILD.bazel" "$tree/rattle/ch20_drawer"

# From them: code and proofs, as plain files.
for part in src specs proofs; do
    [ ! -d "$theirs/$part" ] || cp -rL "$theirs/$part" "$tree/rattle/ch20_drawer"
done

"$tree/rattle/check.sh" verify ch20_claim
# ANCHOR_END: gate
