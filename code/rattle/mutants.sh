#!/bin/bash
# Changes a crate in one place, asks for its proof again, and says what refuses the change
# (Chapter 21). It runs in the container that docker/rattle.sh starts, like check.sh.
#
#   mutants.sh CRATE     reads CRATE/mutants.txt, whose lines are `meaning | text | other text`.
#                        The text has to stand in src/lib.rt exactly once.
#
# The exit status is 1 if a mutant survives, that is, if somebody proved the wrong program.
set -uo pipefail
cd "$(dirname "$0")" || exit
crate=$1 ours=$PWD
tree=$(mktemp -d) && trap 'rm -rf "$tree"' EXIT

# ANCHOR: mutant
# mutant NUMBER MEANING TEXT OTHER
mutant() {
    local copy=$tree/$1/rattle code verdict why more
    mkdir -p "$copy" && ln -s "$ours/../antt" "$tree/$1/antt"
    cp -r check.sh "$crate" "$copy"
    code=$(< "$crate/src/lib.rt")
    [[ $code == *"$3"* && ${code#*"$3"} != *"$3"* ]] || { echo "not there once: $3"; return; }
    printf '%s\n' "${code/"$3"/"$4"}" > "$copy/$crate/src/lib.rt"
    if "$copy/check.sh" prove "$crate" > "$tree/$1/answer"; then
        verdict=SURVIVES why=
    else
        verdict=refused why=$(sed -nE 's/^ +goal ([^ ,]+).*/\1/p' "$tree/$1/answer")
        more=$(tail -n +2 <<< "$why" | wc -l)
        why="$(head -1 <<< "$why")$([ "$more" = 0 ] || echo " + $more")"
        [ -n "$why" ] || why=$(grep -m1 '^error' "$tree/$1/answer" | sed 's/^error: //; s/;.*//')
    fi
    printf '%-8s %-32s %s\n' "$verdict" "$2" "$why"
}
# ANCHOR_END: mutant

# Two at a time: a proof needs memory.
number=0
while IFS='|' read -r meaning text other; do
    number=$((number + 1))
    mutant "$number" "${meaning% }" "$(sed 's/^ //; s/ $//' <<< "$text")" "${other# }" \
        > "$tree/$number.line" &
    ((number % 2)) || wait
done < <(grep -v '^#' "$crate/mutants.txt")
wait
for ((i = 1; i <= number; i++)); do cat "$tree/$i.line"; done | tee "$tree/all"
! grep -qv '^refused' "$tree/all"
