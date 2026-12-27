#!/bin/bash
# Runs one step of the Rattle compiler on one crate of this folder, and prints what it says
# without the lines that differ from run to run. The exit status is the compiler's. It runs
# in the container that docker/rattle.sh starts.
#
#   check.sh prove CRATE     the crate's theorem, and then the types of its code
#   check.sh goals CRATE     every goal of the crate, one on a line, with records cut short
#   check.sh left CRATE      the goals that the default tactic leaves, with what is known
#   check.sh verify CRATE    all theorems below a program and its own, a verdict for its bytes,
#                            and then run it
#   check.sh run CRATE       compile a program and all below it with no proofs, and run it
#                            (`verify` and `run` give it the crate's input.txt to read, or another
#                            file of the crate that follows the name)
#   check.sh prepare         what the others need first: the logic and the contracts of `core`
#   check.sh library         the contracts and theorems of all of Rattle's library
#   check.sh versions        which compiler this is
#
# Rattle's own build does this with Bazel. These are the same steps with the same options, taken
# from its bazel/proofs.bzl, and a crate's name and dependencies are read from its BUILD.bazel.
# One thing is left out: Bazel also gives `verdict` the bodies of the crates below, as hints for the
# optimizer. So a program that uses more of the library gets other bytes there, also verified.
# Rattle's authors warn that steps run by hand may trust an old cache (THREAT_MODEL.md, "Known
# holes"). So whatever is made again here starts without one.
set -uo pipefail
rattle_source=${RATTLE_SOURCE:-/work/rattle/rattle}
cache=${RATTLE_CACHE:-/cache}
rattle=$cache/rattle
threads=${THREADS:-4}
library=$rattle_source/library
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

# describe NAME: sets what the BUILD.bazel of a crate of Rattle's library says about it.
describe() {
    below=(core) options=() unproved=() constants=
    case $1 in
        core) below=() options=(--max-type-depth 2)
            unproved=(any-outline mem object slice-disjoint) ;;
        os) options=(--max-type-depth 1) ;;
        access) below=(core os) options=(--max-type-depth 0) ;;
        heap) below=(core os access) options=(--max-type-depth 4) constants=yes ;;
        global) ;;
        alloc) below=(core global) options=(--max-type-depth 6) constants=yes
            unproved=(alloc object vec) ;;
        std) below=(core os access heap global alloc) options=(--max-type-depth 9) constants=yes
            unproved=(error object rc-object-counts string sync-arc-object-counts) ;;
    esac
}

# with OPTION SUFFIX NAME...: the option with that file of each crate
with() {
    local option=$1 suffix=$2 name
    shift 2
    for name; do echo "$option $cache/library/$name.$suffix"; done
}

library_step() {
    local step=$1 name=$2
    shift 2
    "$rattle" "$step" --crate-name "$name" --library-crates "$(IFS=,; set -- "${below[@]}" "$name"; echo "$*")" \
        --threads "$threads" "$@" "$library/$name/src/lib.rt"
}

# The contracts of a crate of the library, given those below it.
library_contracts() {
    local name=$1 below options unproved constants
    describe "$name"
    rm -rf "$cache/library/$name".{rti,rtc,contracts{,.below,.layouts,.records,.cache}}
    library_step interface "$name" $(with --interface rti "${below[@]}") \
        $(with --codegen-interface rtc "${below[@]}") \
        --output "$cache/library/$name.rti" --codegen-output "$cache/library/$name.rtc" &&
        library_step contracts "$name" $(logic_words logic) --checked-logic "$cache/logic" \
            "${options[@]}" $(with --interface rti "${below[@]}") \
            ${constants:+$(with --codegen-interface rtc "${below[@]}")} \
            $(with --contracts contracts "${below[@]}") \
            $(read_by_contracts "$library/$name") $(antt_files "$library/$name/lemmas" Lemmas/) \
            --untracked --output "$cache/library/$name.contracts"
}

# Its theorem. `--sliced`: a verdict takes only what the program reaches, and checks the types of that.
library_theorem() {
    local name=$1 below options unproved constants
    describe "$name"
    rm -rf "$cache/library/$name.theorem"{,.cache}
    library_step theorem "$name" $(logic_words logic) --checked-logic "$cache/logic" \
        "${options[@]}" $(with --interface rti "${below[@]}") \
        ${constants:+$(with --codegen-interface rtc "${below[@]}")} \
        $(with --contracts contracts "${below[@]}" "$name") \
        $(printf -- '--unproved-module %s-unproved ' "${unproved[@]}" | grep -v 'module -unproved') \
        $(antt_files "$library/$name/proofs") --sliced --untracked --output "$cache/library/$name.theorem"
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

# prepare NAME...: the logic, and the contracts of these crates of the library
prepare() {
    exec 9> "$cache/lock" && flock 9
    local stage books name
    mkdir -p "$cache/library"
    stage=$(cd "$rattle_source/../../stamps" && ls -d [2-5] | tail -1)
    [ -n "$stage" ] || { echo "The bootstrap has not finished stage 2 yet."; return 1; }
    books=$(find "$book" -name '*.antt' -print0 | sort -z | xargs -0 cat | sha256sum)
    once "$stage" compiler take_compiler "$stage" &&
        once "$stage" logic check_logic logic &&
        once "$stage $books" book_logic check_logic book_logic || return
    for name in "${@:-core}"; do
        once "$stage" "library/$name.contracts" library_contracts "$name" || return
    done
    exec 9>&-
}

# The theorems of these crates of the library, for a verdict.
prove_library() {
    prepare "$@" || return
    exec 9> "$cache/lock" && flock 9
    local name
    for name; do
        once "$(cat "$cache/compiler.key")" "library/$name.theorem" library_theorem "$name" || return
    done
    exec 9>&-
}

# What a crate's contracts read: its specs, and the proofs of the laws that its impls owe.
read_by_contracts() {
    antt_files "$1/specs"
    antt_files "$1/proofs" ../proofs/ | grep -E ' \.\./proofs/Impls[./]'
}

# rule CRATE: sets the crate's name, the crates of the library that it reaches, and those of the book
# that it names, from its BUILD.bazel. Every crate has `core`, as with Rattle's rules.
rule() {
    local file=$1/BUILD.bazel
    name=$(sed -nE 's/^ *name = "(.*)",$/\1/p' "$file")
    for root in "$1"/src/{lib.rt,main.rt,main.rs}; do [ ! -e "$root" ] || break; done
    named=(core) reached=(core) ours=()
    if grep -q '"@rattle//library/std"' "$file"; then
        named=(core std) reached=(core os access heap global alloc std)
    fi
    read -ra ours <<< "$(sed -nE 's/^.*"\/\/(ch[0-9a-z_]+)".*$/\1/p' "$file" | tr '\n' ' ')"
}

# theorem CRATE PROOFS OPTION...
theorem() {
    local crate=$1 proofs=$2 name root named reached ours below specs
    rule "$crate"
    shift 2
    # If other crates have read its contracts, its theorem has to be about the same ones.
    specs=$(read_by_contracts "$crate" | sed 's/^--antt/--spec/')
    [ ! -e "$work/$name.contracts" ] || specs="--contracts $work/$name.contracts"
    "$rattle" theorem --crate-name "$name" --output "$work/$name.theorem" --threads "$threads" \
        $(logic_words book_logic) --checked-logic "$cache/book_logic" \
        $(with --interface rti "${named[@]}") $(with --contracts contracts "${reached[@]}") \
        $(for below in "${ours[@]}"; do echo "--interface $work/$below.rti --contracts $work/$below.contracts"; done) \
        $specs $(antt_files "$proofs") --untracked "$@" "$root" 2>&1
}

# What the crates above a library of the book need of it: its interface and its contracts.
publish() {
    local name root named reached ours
    rule "$1"
    "$rattle" interface --crate-name "$name" --output "$work/$name.rti" \
        --codegen-output "$work/$name.rtc" $(with --interface rti "${named[@]}") \
        $(with --codegen-interface rtc "${named[@]}") "$root" 2>&1 &&
        "$rattle" contracts --crate-name "$name" --output "$work/$name.contracts" --threads "$threads" \
            $(logic_words book_logic) --checked-logic "$cache/book_logic" \
            $(with --interface rti "${named[@]}") $(with --contracts contracts "${reached[@]}") \
            $(read_by_contracts "$1") --untracked "$root" 2>&1
}

prove() {
    local name root named reached ours below
    rule "$1"
    for below in "${ours[@]}"; do publish "$below" || return; done
    theorem "$1" "$1/proofs" || return
    echo "The theorem of $name is checked."
    "$rattle" typing --crate-name "$name" --output "$work/$name.typing" --threads "$threads" \
        $(logic_words book_logic) --checked-logic "$cache/book_logic" \
        $(with --contracts contracts "${reached[@]}") \
        $(for below in "${ours[@]}"; do echo "--contracts $work/$below.contracts"; done) \
        --untracked "$work/$name.theorem" 2>&1 || return
    echo "The types of its code are checked."
}

verify() {
    local name root named reached ours below theorems=()
    rule "$1"
    for below in "${ours[@]}"; do
        publish "$below" && theorem "$below" "$below/proofs" || return
        theorems+=("$work/$below.theorem")
    done
    theorem "$1" "$1/proofs" || return
    "$rattle" verdict --crate-name "$name" --output "$work/$name" --threads "$threads" \
        $(logic_words book_logic) --checked-logic "$cache/book_logic" \
        $(for below in "${reached[@]}"; do echo "$cache/library/$below.theorem"; done) \
        "${theorems[@]}" "$work/$name.theorem" 2>&1 || return
    echo "Verdict: the bytes of $name are verified."
    start_program "$work/$name" "$1/${2-input.txt}"
}

# The program's status is part of what it says. What the shell says about a panic has a process
# number in it, and is left out.
start_program() {
    local input=$2
    [ -e "$input" ] || input=/dev/null
    { chmod +x "$1" && "$1" < "$input" 2>&1; } 2>/dev/null
    echo "exit status $?"
}

# trial CRATE LINE...: the goals that are left if proofs/Lib.antt has only these lines
trial() {
    local crate=$1
    shift
    mkdir "$work/proofs" || return
    # Only a crate with a loop or a recursion has one.
    [ ! -e "$crate/proofs/Invariants.antt" ] || cp "$crate/proofs/Invariants.antt" "$work/proofs/"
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
    local name root named reached ours below crates=()
    rule "$1"
    for below in "${ours[@]}"; do crates+=("$below=$below/src/lib.rt,core,std"); done
    crates+=("$name=$root,core,std$(printf ',%s' "${ours[@]}" | sed 's/,$//')")
    "$rattle" build --unproved --threads "$threads" --crate-name "$name" --output "$work/$name" \
        --library-crates core,os,access,heap,global,alloc,std \
        "core=$library/core/src/lib.rt" "os=$library/os/src/lib.rt,core" \
        "access=$library/access/src/lib.rt,core,os" \
        "heap=$library/heap/src/lib.rt,core,access,os" \
        "global=$library/global/src/lib.rt,core" "alloc=$library/alloc/src/lib.rt,core,global" \
        "std=$library/std/src/lib.rt,core,access,alloc,global,heap,os" "${crates[@]}" 2>&1 || return
    start_program "$work/$name" "$1/${2-input.txt}"
}

versions() {
    echo "Rattle $(cat "$cache/compiler.key") $(sha256sum < "$rattle" | cut -c1-16)"
}

work=$(mktemp -d) && trap 'rm -rf "$work"' EXIT
all=(core os access heap global alloc std)
case ${1-} in
    prepare | versions) prepare core && "$1" ;;
    library) prove_library "${all[@]}" ;;
    prove | goals | left | run) rule "$2" && prepare "${reached[@]}" && "$@" ;;
    verify) rule "$2" && prove_library "${reached[@]}" && "$@" ;;
    *) sed -n '2,/^set/{/^set/d;s/^# \{0,1\}//p;}' "$0"; exit 2 ;;
esac
