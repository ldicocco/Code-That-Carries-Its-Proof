#!/bin/bash
# Runs one step of the Rattle compiler on one crate of this folder, and prints what it says
# without the lines that differ from run to run. The exit status is the compiler's. It runs
# in the container that docker/rattle.sh starts.
#
#   check.sh prove CRATE           the crate's theorem, and then the types of its code
#   check.sh goals CRATE           every goal of the crate, one on a line, with records cut short
#   check.sh left CRATE            the goals that the default tactic leaves, with what is known
#   check.sh run CRATE [CRATE...]  compile it, the crates below it and Rattle's library with no
#                                  proofs, and run it
#   check.sh prepare               only what the others need first; about 3 minutes, once
#   check.sh versions              which compiler this is
#
# Rattle's own build does this with Bazel, which also proves the library and links a verdict.
# Here a crate is proved against the contracts of Rattle's crate `core`, and `core` is not
# proved again. Its contracts and the logic below them are checked when they are prepared.
set -uo pipefail
rattle_source=${RATTLE_SOURCE:-/work/rattle/rattle}
cache=${RATTLE_CACHE:-/cache}
rattle=$cache/rattle
threads=${THREADS:-4}
cd "$(dirname "$0")" || exit
book=$(cd ../antt/src && pwd)
# What Rattle's build sets too: larger pages, and more memory at a time.
export GLIBC_TUNABLES=glibc.malloc.top_pad=67108864:glibc.malloc.hugetlb=1:glibc.malloc.tcache_count=1000

# `NAME FOLDER` for each library of the logic, in the order of Rattle's bazel/BUILD.bazel.
libraries() {
    sed -En 's|^ *"(//[^"]*)": "([A-Za-z]+)",?|\2 \1|p
             s|.*libraries = \{"(//[^"]*)": "([A-Za-z]+)"\}.*|\2 \1|p' "$rattle_source/bazel/BUILD.bazel" |
        sed -E 's|//antt:std$|antt/lib|; s|//antt:text$|antt/lib/native-text|
                s|//antt:(native\|reals)$|antt/lib/\1|; s|//antt:|antt/port/|
                s|//logic/linux/table$|build/call-table|; s| //| |; s|$|/src|' |
        while read -r name folder; do echo "$name $rattle_source/$folder"; done
}

# hash NAME FOLDER: the line by which the compiler knows a library.
hash() {
    (cd "$2" && find -L . -name '*.antt' -printf '%P\0' | sort -z) |
        xargs -0 bash "$rattle_source/bazel/hash_library.sh" "$1" "$2"
}

# The logic that is checked in $cache/$1, as options. The book's library comes last.
logic_words() {
    echo "--logic-hashes $cache/$1.hashes"
    libraries | while read -r name folder; do echo "--logic $name=$folder"; done
    [ "$1" = logic ] || echo "--logic book=$book"
}

# check_logic NAME
check_logic() {
    libraries | while read -r name folder; do hash "$name" "$folder"; done > "$cache/$1.hashes"
    [ "$1" = logic ] || hash book "$book" >> "$cache/$1.hashes"
    rm -rf "${cache:?}/$1"
    "$rattle" logic --crate-name "checked_$1" --output "$cache/$1" --threads "$threads" \
        $(logic_words "$1")
}

# antt_files FOLDER [PREFIX]: `--antt NAME=FILE` for each file
antt_files() {
    [ -d "$1" ] && find "$1" -name '*.antt' -printf '%P\n' | sort |
        while read -r file; do echo "--antt ${2-}$file=$1/$file"; done
}

check_core() {
    local core=$rattle_source/library/core
    "$rattle" interface --crate-name core --library-crates core --output "$cache/core.rti" \
        --codegen-output "$cache/core.rtc" "$core/src/lib.rt" &&
        "$rattle" contracts --crate-name core --library-crates core --output "$cache/core.contracts" \
            --threads "$threads" $(logic_words logic) --checked-logic "$cache/logic" --max-type-depth 2 \
            $(antt_files "$core/specs") $(antt_files "$core/lemmas" Lemmas/) \
            $(antt_files "$core/proofs" ../proofs/ | grep ' \.\./proofs/Impls[./]') \
            --untracked "$core/src/lib.rt"
}

# once KEY NAME COMMAND...: runs it unless it has succeeded for this key
once() {
    local key=$1 name=$2
    shift 2
    [ "$(cat "$cache/$name.key" 2>/dev/null)" != "$key" ] || return 0
    rm -f "$cache/$name.key"
    "$@" > "$cache/$name.log" 2>&1 || { cat "$cache/$name.log"; return 1; }
    echo "$key" > "$cache/$name.key"
}

# The newest compiler that the bootstrap has finished.
take_compiler() { install "$rattle_source/build/stage$1/rattle" "$rattle"; }

prepare() {
    exec 9> "$cache/lock" && flock 9
    local stage books
    stage=$(cd "$rattle_source/../../stamps" && ls -d [2-5] | tail -1)
    [ -n "$stage" ] || { echo "The bootstrap has not finished stage 2 yet."; return 1; }
    books=$(find "$book" -name '*.antt' -print0 | sort -z | xargs -0 cat | sha256sum)
    once "$stage" compiler take_compiler "$stage" &&
        once "$stage" logic check_logic logic &&
        once "$stage" core check_core &&
        once "$stage $books" book_logic check_logic book_logic
    local status=$?
    exec 9>&-
    return $status
}

# theorem CRATE PROOFS OPTION...
theorem() {
    local crate=$1 proofs=$2 name
    name=$(basename "$crate")
    shift 2
    "$rattle" theorem --crate-name "$name" --output "$work/$name.theorem" --threads "$threads" \
        $(logic_words book_logic) --checked-logic "$cache/book_logic" \
        --interface "$cache/core.rti" --codegen-interface "$cache/core.rtc" \
        --contracts "$cache/core.contracts" $(antt_files "$proofs") --untracked "$@" \
        "$crate/src/lib.rt" 2>&1
}

prove() {
    local name
    name=$(basename "$1")
    theorem "$1" "$1/proofs" || return
    echo "The theorem of $name is checked."
    "$rattle" typing --crate-name "$name" --output "$work/$name.typing" --threads "$threads" \
        $(logic_words book_logic) --checked-logic "$cache/book_logic" \
        --contracts "$cache/core.contracts" --untracked "$work/$name.theorem" 2>&1 || return
    echo "The types of its code are checked."
}

# trial CRATE LINE...: the goals that are left if proofs/Lib.antt has only these lines
trial() {
    local crate=$1
    shift
    mkdir "$work/proofs" && cp "$crate/proofs/Invariants.antt" "$work/proofs/" || return
    printf '%s\n' 'from RattleGenerated.Prelude use ThisTarget' \
        'mod proofs ⦃this_target : ThisTarget⦄ where' "$@" > "$work/proofs/Lib.antt"
    theorem "$crate" "$work/proofs" --trial
}

left() { trial "$1" 'pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic'; }

goals() {
    trial "$1" > "$work/out"
    local status=$?
    grep -q '^ *goal ' "$work/out" || cat "$work/out"
    # `{ … }` for a record, from the innermost outwards.
    sed -nE '/^ *goal /{s/^ *//; :again; s/\{ [^{}…][^{}]*(\{ … \}[^{}]*)*\}/{ … }/; t again; p;}' "$work/out"
    return $status
}

run() {
    local library=$rattle_source/library name=$1 crate crates=()
    shift
    for crate; do crates+=("$crate=$crate/src/lib.rt,core,std"); done
    crates+=("$name=$name/src/main.rt,core,std$(printf ',%s' "$@")")
    "$rattle" build --unproved --threads "$threads" --crate-name "$name" --output "$work/$name" \
        --library-crates core,os,access,heap,global,alloc,std \
        "core=$library/core/src/lib.rt" "os=$library/os/src/lib.rt,core" \
        "access=$library/access/src/lib.rt,core,os" \
        "heap=$library/heap/src/lib.rt,core,access,os" \
        "global=$library/global/src/lib.rt,core" "alloc=$library/alloc/src/lib.rt,core,global" \
        "std=$library/std/src/lib.rt,core,access,alloc,global,heap,os" "${crates[@]}" 2>&1 &&
        "$work/$name"
}

versions() {
    echo "Rattle $(cat "$cache/compiler.key") $(sha256sum < "$rattle" | cut -c1-16)"
}

work=$(mktemp -d) && trap 'rm -rf "$work"' EXIT
case ${1-} in
    prepare) prepare ;;
    prove | goals | left | run | versions) prepare && "$@" ;;
    *) sed -n '2,/^set/{/^set/d;s/^# \{0,1\}//p;}' "$0"; exit 2 ;;
esac
