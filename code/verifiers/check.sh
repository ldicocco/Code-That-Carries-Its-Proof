#!/bin/bash
# Runs one of the four verifiers of Chapters 17 and 22 on one case, and prints what it says without
# the lines that differ from run to run: progress, times, colors. The exit status is that of
# the verifier. It runs in the image `rattle-book/verifiers`, in any working directory.
#
#   check.sh kani HARNESS          a harness of till/src/proofs.rs
#   check.sh kani HARNESS discount one of discount/src/proofs.rs (Chapter 22)
#   check.sh verus FILE            a file below verus/
#   check.sh creusot FILE          a file below creusot/
#   check.sh aeneas translate      till/src/lib.rs again to Lean: is Till.lean its image?
#   check.sh aeneas FILE           a Lean file below aeneas/
#   check.sh versions              what is installed
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
tool=${1:?which tool?} what=${2-} crate=${3-till}
export CARGO_TERM_COLOR=never CARGO_TERM_QUIET=true NO_COLOR=1
work=$(mktemp -d) && trap 'rm -rf "$work"' EXIT

kani() {
    cp -r "$here/$crate" "$work/" && cd "$work/$crate" || return
    cargo kani --harness "$what" --output-format terse \
        -Z concrete-playback --concrete-playback=print > "$work/out" 2>&1
    local status=$?
    # From the verdict on. A counterexample comes as a unit test whose name ends in a hash.
    sed -n '/^VERIFICATION RESULT:/,/^Manual Harness Summary:/p' "$work/out" \
        | sed -E '/^(Verification Time|Manual Harness Summary|INFO:|WARNING: Kani could not|The concrete playback|```)/d; s/ +$//; s/^(fn kani_concrete_playback_.*)_[0-9]+\(/\1(/'
    grep -q '^VERIFICATION RESULT:' "$work/out" || cat "$work/out"
    return $status
}

verus() {
    cd "$here/verus" && command verus "$what" 2>&1
}

creusot() {
    cp -r "$here/creusot" "$work/split" && cd "$work/split" || return
    [ "$what" = src/lib.rs ] || cp "$what" src/lib.rs || return
    # Creusot's library, compiled when the image was built.
    [ -d /opt/warm/target ] && cp -a /opt/warm/target .
    cargo creusot > "$work/out" 2>&1
    local status=$?
    # How many goals a proof falls into depends on how quick the provers were.
    grep -vE '^ +(Compiling|Checking|Finished|Blocking|Updating|Locking|Adding) |inexistent file' \
        "$work/out" | sed -E "s#$work/split/##g; s# \([0-9]+/[0-9]+\)\$##"
    return $status
}

aeneas() {
    if [ "$what" = translate ]; then
        cp -r "$here/till" "$work/" && cd "$work/till" || return
        charon cargo --preset=aeneas --start-from crate::split_into \
            --start-from crate::add_tip > "$work/out" 2>&1 \
            && command aeneas -backend lean -dest "$work/lean" till.llbc >> "$work/out" 2>&1 \
            || { cat "$work/out"; return 1; }
        diff "$here/aeneas/Till.lean" "$work/lean/Till.lean" && echo "Till.lean is up to date."
        return
    fi
    # Chapter 1's file is written for Lean 4.34.1. This Lean's `omega` uses one axiom more,
    # and so the list of axioms at its end does not apply.
    local lean
    lean="$(cd "$AENEAS_LEAN" && elan which lean)" && cd "$work" || return
    LEAN_PATH="$(cd "$AENEAS_LEAN" && lake env printenv LEAN_PATH):$work"
    export LEAN_PATH
    cp "$here/aeneas/Till.lean" . && cp "$here/aeneas/$what" . || return
    sed '/ANCHOR: axioms/,/ANCHOR_END: axioms/d' "$here/../lean/Book/Ch01/Split.lean" > Bill.lean
    "$lean" -o Till.olean -i Till.ilean Till.lean \
        && "$lean" -o Bill.olean Bill.lean \
        && "$lean" "$(basename "$what")" 2>&1 && echo "Lean has accepted $what."
}

versions() {
    cargo kani --version
    command verus --version | sed -n 's/^ *Version: /verus /p'
    cargo creusot version | head -4
    command aeneas -version
}

case $tool in
    kani | verus | creusot | aeneas) "$tool" ;;
    versions) versions ;;
    *) sed -n '2,/^set/s/^# \{0,1\}//p' "$0"; exit 2 ;;
esac
