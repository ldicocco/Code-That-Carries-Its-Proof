#!/usr/bin/env python3
"""Check every program and every proof of the book.

Seven kinds of artifacts, each with a directive on one of its first lines (`//` in Rust,
`--` in AnTT):

rust            code/rust/examples/chNN_*.rs
                `harness: run [timeout=SECONDS] [args="..."]`. Its output is compared
                with code/rust/output/NAME.txt.
compile-fail    code/rust/compile_fail/chNN_*.rs
                `harness: compile-fail E0382 [...]` or `harness: compile-fail "a text"`.
                rustc must refuse it, with these codes or texts, and its diagnostics are
                compared with NAME.stderr beside it.
lean            code/lean/Book/**/*.lean, built with `lake build`. Any message is a
                failure: outputs that the book shows stand in `#guard_msgs`. Then
                `leanchecker` gives the finished files to Lean's kernel once more.
antt            code/antt/src/**/*.antt, checked with `antt check src`: no hole, no error.
                Then `antt-core` checks everything again with AnTT's second kernel.
antt-message    code/antt/messages/src/chNN_*.antt, files whose messages the book shows.
                `harness: refused KIND [KIND ...]`: AnTT must refuse the file with errors
                of these kinds. `harness: goals`: the file has holes, and AnTT prints their
                goals. `harness: nf NAME` and `harness: type NAME`: it prints a normal form
                or a type. The output is compared with code/antt/messages/NAME.txt.

verifier        the cases of code/verifiers/, which code/verifiers/check.sh runs in the image
                `verifiers`: Kani, Verus, Creusot and Aeneas. Each must accept or refuse as
                the table VERIFIED says, with the texts that it names, and what it prints is
                compared with code/verifiers/output/NAME.txt. The values of Kani's
                counterexamples are compared on arm64 only, where they were recorded. Without
                the image, these cases are skipped, and the report says so.

rattle          the cases of code/rattle/, which code/rattle/check.sh runs in the container that
                docker/rattle.sh starts from the bootstrap of the compiler: a crate's proofs,
                the goals that are left without them, or its program. The table CRATES says
                what each must do, and the output is compared with
                code/rattle/output/NAME.txt. Without the container, they are skipped, too.

A snapshot is written by `--bless`, never by hand. A run without --only also reports the
snapshots that nothing produces any more.

AnTT runs from the PATH, or from $ANTT_HOME's image: without an `antt` on the PATH, the
harness starts the `workbench` image (docker/README.md) and runs it there. `--platform
linux/amd64` does the same on x86-64, the only platform on which AnTT's authors vouch for
its verdicts.

Usage:
    tools/run_examples.py                       # everything that this machine can run
    tools/run_examples.py --only ch03           # one chapter (or appc, or a name's start)
    tools/run_examples.py --kind antt lean      # some kinds
    tools/run_examples.py --only ch03 --bless   # rewrite its snapshots
"""

from __future__ import annotations

import argparse
import difflib
import functools
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
from collections.abc import Callable, Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path

from book import ANTT, LEAN, RATTLE, ROOT, RUST, VERIFIERS

OUTPUT = RUST / "output"
COMPILE_FAIL = RUST / "compile_fail"
MESSAGES = ANTT / "messages"
KINDS = ["rust", "compile-fail", "lean", "antt", "antt-message", "verifier", "rattle"]

DIRECTIVE_RE = re.compile(r"^\s*(?://|--|#)\s*harness:\s*(.+)$")
LEAN_MESSAGE_RE = re.compile(r"^(warning|info|error): (.*\.lean:\d+:\d+: .*)$")


@dataclass
class Result:
    kind: str
    name: str
    ok: bool
    detail: str = ""
    seconds: float = 0.0


@dataclass
class Directive:
    mode: str
    words: list[str]
    options: dict[str, str]


def directive(path: Path) -> Directive | None:
    for line in path.read_text().splitlines()[:5]:
        if m := DIRECTIVE_RE.match(line):
            mode, *rest = shlex.split(m.group(1))
            options = dict(word.split("=", 1) for word in rest if re.match(r"\w+=", word))
            return Directive(mode, [w for w in rest if not re.match(r"\w+=", w)], options)
    return None


def selected(name: str, only: str | None) -> bool:
    """`ch2` and `ch02` select chapter 2 and not chapter 20; anything else is a prefix."""
    if not only:
        return True
    if m := re.fullmatch(r"ch(\d+)", only, re.I):
        return name.lower().startswith(f"ch{int(m.group(1)):02d}")
    return name.lower().startswith(only.lower())


def compare(kind: str, name: str, snapshot: Path, text: str, bless: bool) -> Result:
    """Compares an output with its snapshot, or writes the snapshot."""
    if bless:
        snapshot.parent.mkdir(parents=True, exist_ok=True)
        changed = not snapshot.exists() or snapshot.read_text() != text
        snapshot.write_text(text)
        return Result(kind, name, True, "blessed" if changed else "")
    if not snapshot.exists():
        return Result(kind, name, False,
                      f"no snapshot {snapshot.relative_to(ROOT)}: run with --bless\n{text}")
    expected = snapshot.read_text()
    if expected == text:
        return Result(kind, name, True)
    lines = difflib.unified_diff(expected.splitlines(), text.splitlines(),
                                 "snapshot", "actual", lineterm="", n=2)
    return Result(kind, name, False, "\n".join(list(lines)[:60]))


# ------------------------------------------------------------------ Rust

def cargo_env() -> dict[str, str]:
    return {"CARGO_TERM_COLOR": "never", **os.environ}


def run_rust(only: str | None, bless: bool) -> Iterator[Result]:
    programs = {path.stem: directive(path) for path in sorted((RUST / "examples").glob("*.rs"))
                if selected(path.stem, only)}
    if not programs:
        return
    build = subprocess.run(["cargo", "build", "--quiet", "--examples"], cwd=RUST,
                           capture_output=True, text=True, env=cargo_env())
    if build.returncode or build.stderr.strip():
        yield Result("rust", "cargo build --examples", False,
                     f"errors or warnings:\n{build.stderr[-3000:]}")
        return
    target = Path(os.environ.get("CARGO_TARGET_DIR", RUST / "target"))
    for name, d in programs.items():
        if d is None or d.mode != "run":
            yield Result("rust", name, False, "needs a `// harness: run` line")
            continue
        start = time.time()
        try:
            res = subprocess.run([target / "debug" / "examples" / name,
                                  *shlex.split(d.options.get("args", ""))],
                                 cwd=RUST, capture_output=True, text=True,
                                 timeout=float(d.options.get("timeout", 60)))
        except subprocess.TimeoutExpired:
            yield Result("rust", name, False, "timed out")
            continue
        if res.returncode:
            yield Result("rust", name, False, f"exit status {res.returncode}\n"
                         f"{res.stdout[-1500:]}{res.stderr[-1500:]}")
            continue
        result = compare("rust", name, OUTPUT / f"{name}.txt", res.stdout, bless)
        result.seconds = time.time() - start
        yield result


@functools.cache
def std_source_paths() -> tuple[str, str]:
    """Where the standard library's source is on this machine, and the path that rustc
    prints when it is not installed."""
    def rustc(*args: str) -> str:
        return subprocess.run(["rustc", *args], cwd=RUST, capture_output=True, text=True,
                              check=True).stdout
    commit = re.search(r"^commit-hash: (\S+)$", rustc("-vV"), re.M)
    source = Path(rustc("--print", "sysroot").strip()) / "lib/rustlib/src/rust"
    return str(source), f"/rustc/{commit.group(1) if commit else '?'}"


TRAILER_RE = re.compile(r"^(error: aborting due to .*|For more information about .*|"
                        r"Some errors have detailed explanations.*)$")


def run_compile_fail(only: str | None, bless: bool) -> Iterator[Result]:
    for path in sorted(COMPILE_FAIL.glob("*.rs")):
        if not selected(path.stem, only):
            continue
        d = directive(path)
        if d is None or d.mode != "compile-fail" or not d.words:
            yield Result("compile-fail", path.stem, False,
                         "needs a `// harness: compile-fail CODE` line")
            continue
        with tempfile.TemporaryDirectory() as tmp:
            res = subprocess.run(
                ["rustc", "--edition", "2024", "--crate-type", "lib", "--emit=metadata",
                 "--color", "never", "-A", "warnings", "--crate-name", path.stem,
                 "-o", f"{tmp}/out.rmeta", str(path.relative_to(RUST))],
                cwd=RUST, capture_output=True, text=True)
        missing = [w for w in d.words
                   if (f"error[{w}]" if re.fullmatch(r"E\d{4}", w) else w) not in res.stderr]
        if res.returncode == 0 or missing:
            yield Result("compile-fail", path.stem, False,
                         f"expected {', '.join(d.words)}, got:\n{res.stderr[-2500:]}")
            continue
        local, portable = std_source_paths()
        lines = [ln.rstrip() for ln in res.stderr.replace(local, portable).splitlines()
                 if not TRAILER_RE.match(ln)]
        yield compare("compile-fail", path.stem, path.with_suffix(".stderr"),
                      "\n".join(lines).rstrip() + "\n", bless)


# ------------------------------------------------------------------ Lean

def run_lean(only: str | None, bless: bool) -> Iterator[Result]:
    modules = [".".join(path.relative_to(LEAN).with_suffix("").parts)
               for path in sorted((LEAN / "Book").rglob("*.lean"))]
    modules = [m for m in modules if selected(m.split(".")[1], only and only.split("_")[0])]
    if not modules:
        return
    if not shutil.which("lake"):
        yield Result("lean", "lake build", False, "no `lake`: install elan, or use the image")
        return
    start = time.time()
    res = subprocess.run(["lake", "build", *modules], cwd=LEAN, capture_output=True, text=True)
    output = res.stdout + res.stderr
    messages = [ln for ln in output.splitlines() if LEAN_MESSAGE_RE.match(ln.strip())]
    ok = res.returncode == 0 and not messages
    yield Result("lean", "lake build", ok, "" if ok else output[-4000:],
                 time.time() - start)
    if ok:
        start = time.time()
        res = subprocess.run(["lake", "env", "leanchecker", *modules], cwd=LEAN,
                             capture_output=True, text=True)
        yield Result("lean", "leanchecker", res.returncode == 0,
                     (res.stdout + res.stderr)[-4000:], time.time() - start)


# ------------------------------------------------------------------ AnTT

class Box:
    """Runs commands in this repository, on this machine or in one container that lives as
    long as the harness."""

    def __init__(self, image: str | None, *options: str) -> None:
        self.container = None
        if image:
            self.container = subprocess.run(
                ["docker", "run", "--detach", "--rm", "--init", *options,
                 "--volume", f"{ROOT}:/book", image, "sleep", "infinity"],
                capture_output=True, text=True, check=True).stdout.strip()

    def run(self, folder: Path, *command: str) -> subprocess.CompletedProcess[str]:
        if self.container:
            where = Path("/book") / folder.relative_to(ROOT)
            command = ("docker", "exec", "--workdir", str(where), self.container, *command)
        return subprocess.run(command, cwd=folder, text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT)

    @classmethod
    def running(cls, name: str) -> Box | None:
        """The container of this name, if it runs. `close` is not for this one."""
        res = subprocess.run(["docker", "container", "inspect", "--format", "{{.State.Running}}",
                              name], capture_output=True, text=True)
        if res.stdout.strip() != "true":
            return None
        box = cls(None)
        box.container = name
        return box

    def close(self) -> None:
        if self.container:
            subprocess.run(["docker", "rm", "--force", self.container], capture_output=True)


def antt_box(platform: str | None) -> Box:
    if shutil.which("antt") and not platform:
        return Box(None)
    volume = f"rattle-book-antt-cache-{(platform or 'native').replace('/', '-')}"
    options = ["--volume", f"{volume}:/cache", "--env", "ANTT_CACHE_DIR=/cache"]
    if not platform:
        return Box("rattle-book/workbench", *options)
    return Box(f"rattle-book/workbench:{platform.split('/')[-1]}", "--platform", platform, *options)


# What a clean check says of modules that have nothing to say.
NOISE_RE = re.compile(r"admitted \(unchanged|, 0 rejected, 0 with holes")
# Lines that count declarations or tell what came from the cache. They differ from run to
# run, so no snapshot has them.
COUNTS_RE = re.compile(r"^\S+\.antt: (\d+ declaration\(s\) admitted|note: (this answer rests on|proofs are not computed))")


# Everything once more from an empty cache, and then by AnTT's second kernel.
RECHECK = """
cache=$(mktemp -d) && trap 'rm -r "$cache"' EXIT &&
ANTT_CACHE_DIR=$cache antt check . > /dev/null 2>&1 &&
antt-core --allow-native-ext nat "$cache"
"""


def run_antt(box: Box, only: str | None, bless: bool) -> Iterator[Result]:
    start = time.time()
    res = box.run(ANTT, "antt", "check", "src")
    output = "\n".join(ln for ln in res.stdout.splitlines() if not NOISE_RE.search(ln))
    yield Result("antt", "antt check src", res.returncode == 0,
                 "" if res.returncode == 0 else output[-6000:], time.time() - start)
    if res.returncode == 0:
        start = time.time()
        res = box.run(ANTT, "sh", "-c", RECHECK)
        yield Result("antt", "antt-core", res.returncode == 0,
                     "" if res.returncode == 0 else res.stdout[-4000:], time.time() - start)


def message(box: Box, path: Path, bless: bool) -> Result:
    kind, name, project = "antt-message", path.stem, MESSAGES
    file = str(path.relative_to(project))
    match directive(path):
        case Directive("refused", kinds) if kinds:
            res = box.run(project, "antt", "check", file)
            missing = [k for k in kinds if f"{k}: " not in res.stdout and k not in res.stdout]
            if res.returncode != 1 or missing:
                return Result(kind, name, False, f"expected a refusal with {', '.join(kinds)}, "
                              f"got exit status {res.returncode}:\n{res.stdout[-3000:]}")
        case Directive("goals"):
            res = box.run(project, "antt", "check", "--allow-holes", file)
            if res.returncode != 0:
                return Result(kind, name, False, res.stdout[-3000:])
        case Directive("nf" | "type" as command, [definition]):
            res = box.run(project, "antt", command, file, definition)
            if res.returncode != 0:
                return Result(kind, name, False, res.stdout[-3000:])
        case _:
            return Result(kind, name, False, "needs a `-- harness: refused KIND`, `goals`, "
                          "`nf NAME` or `type NAME` line")
    lines = [ln.removeprefix("src/") for ln in res.stdout.splitlines() if not COUNTS_RE.match(ln)]
    return compare(kind, name, MESSAGES / f"{name}.txt", "\n".join(lines).rstrip() + "\n", bless)


def run_antt_messages(box: Box, only: str | None, bless: bool) -> Iterator[Result]:
    paths = [p for p in sorted((MESSAGES / "src").glob("*.antt"))
             if p.stem != "Lib" and selected(p.stem, only)]
    listed = set(re.findall(r"^mod (\w+)$", (MESSAGES / "src/Lib.antt").read_text(), re.M))
    for path in paths:
        if path.stem not in listed:
            yield Result("antt-message", path.stem, False, "src/Lib.antt has no `mod` line for it")
    with ThreadPoolExecutor(8) as pool:
        yield from pool.map(lambda p: message(box, p, bless), paths)


# ------------------------------------------------------------------ Kani, Verus, Creusot, Aeneas

@dataclass
class Case:
    command: str                # what follows `check.sh`, or another script with its arguments
    accepted: bool
    texts: tuple[str, ...] = ()     # what the output must contain


VERIFIED = {
    "ch07_verus_view": Case("verus view.rs", True, ("4 verified, 0 errors",)),
    "ch17_kani_split_into": Case("kani split_into_is_fair", True, ("SUCCESSFUL",)),
    "ch17_kani_naive_into": Case("kani naive_into_is_fair", False, ("no cent is lost",)),
    "ch22_kani_before": Case("kani before discount", False, ("multiply with overflow",)),
    "ch22_kani_after": Case("kani after discount", True, ("SUCCESSFUL",)),
    "ch17_kani_bound_too_small": Case("kani bound_too_small", False, ("unwinding assertion",)),
    "ch17_kani_how_many_guests": Case("kani how_many_guests", False, ("somebody to divide by",)),
    "ch17_verus_split": Case("verus split.rs", True, ("6 verified, 0 errors",)),
    "ch17_verus_naive": Case("verus refused/naive.rs", False, ("postcondition not satisfied",)),
    "ch17_verus_no_limit": Case("verus refused/no_limit.rs", False, ("division by zero",)),
    "ch17_creusot_split": Case("creusot src/lib.rs", True, ("Proved",)),
    "ch17_creusot_naive": Case("creusot refused/naive.rs", False, ("naive_into: ✘",)),
    "ch17_aeneas_translate": Case("aeneas translate", True),
    "ch17_aeneas_split_fair": Case("aeneas SplitFair.lean", True),
    "ch17_aeneas_no_limit": Case("aeneas refused/NoLimit.lean", False, ("unsolved goals",)),
}
VERIFIERS_IMAGE = "rattle-book/verifiers"
# One value of a counterexample as Kani prints it, as a comment and then as its bytes. The solver
# may find other values on another processor, and they are as good as the recorded ones.
KANI_VALUE_RE = re.compile(r"^ *// .+\n *vec!\[\d+(?:, \d+)*\],$", re.M)
RECORDED_ON = "arm64"


def differs_in_values_only(recorded: str, text: str) -> bool:
    """Are these two outputs of Kani the same, except for the values of the counterexample?"""
    return recorded != text and (KANI_VALUE_RE.sub("a value", recorded)
                                 == KANI_VALUE_RE.sub("a value", text))


def check_case(kind: str, name: str, case: Case, box: Box, folder: Path, bless: bool,
               any_values: bool = False) -> Result:
    """Runs one case with a script of the folder, which has to end as the case says. With
    `any_values`, a counterexample may have other values than the recorded one."""
    start = time.time()
    words = case.command.split()
    script = [f"./{words[0]}", *words[1:]] if words[0].endswith(".sh") else ["./check.sh", *words]
    res = box.run(folder, *script)
    missing = [text for text in case.texts if text not in res.stdout]
    if (res.returncode == 0) != case.accepted or missing:
        return Result(kind, name, False,
                      f"expected {'success' if case.accepted else 'a refusal'}"
                      f"{' with ' if case.texts else ''}{', '.join(case.texts)}, "
                      f"got exit status {res.returncode}:\n{res.stdout[-3000:]}")
    snapshot = folder / "output" / f"{name}.txt"
    if (any_values and snapshot.exists()
            and differs_in_values_only(snapshot.read_text(), res.stdout)):
        result = Result(kind, name, True, f"other values than on {RECORDED_ON}")
    else:
        result = compare(kind, name, snapshot, res.stdout, bless)
    result.seconds = time.time() - start
    return result


def run_verifiers(only: str | None, bless: bool) -> Iterator[Result]:
    cases = {name: case for name, case in VERIFIED.items() if selected(name, only)}
    if not cases:
        return
    image = subprocess.run(["docker", "image", "inspect", "--format", "{{.Architecture}}",
                            VERIFIERS_IMAGE], capture_output=True, text=True)
    if image.returncode:
        print(f"skip verifier      {len(cases)} cases: there is no image {VERIFIERS_IMAGE} "
              "(docker/README.md)", flush=True)
        return
    any_values = image.stdout.strip() != RECORDED_ON
    box = Box(VERIFIERS_IMAGE)
    try:
        with ThreadPoolExecutor(3) as pool:
            yield from pool.map(lambda name: check_case("verifier", name, cases[name], box,
                                                        VERIFIERS, bless, any_values), cases)
    finally:
        box.close()


# ------------------------------------------------------------------ Rattle

CRATES = {
    "ch02_seven": Case("verify ch02_seven", True, ("Verdict", "exit status 7")),
    "ch02_max": Case("verify ch02_max", True, ("Verdict", "exit status 9")),
    "ch02_max_by_hand": Case("prove ch02_max_by_hand", True),
    "ch02_max_open": Case("prove refused/ch02_max_open", False, ("goal returns",)),
    "ch02_min": Case("prove refused/ch02_min", False, ("goal returns",)),
    "ch02_bill": Case("verify ch02_bill", True, ("Verdict", "exit status 0")),
    "ch02_nobody": Case("prove refused/ch02_nobody", False, ("goal nonzero_div-result",)),
    "ch02_lost": Case("prove refused/ch02_lost", False, ("goal returns",)),
    "ch02_tip": Case("prove refused/ch02_tip", False, ("goal overflow_add-result",)),
    "ch02_tip_unproved": Case("run refused/ch02_tip", True, ("no theorem covers it",)),
    "ch02_index": Case("prove refused/ch02_index", False, ("goal in_bounds-xs",)),
    "ch02_index_unproved": Case("run refused/ch02_index", True, ("no theorem covers it",)),
    "ch02_tip_rust": Case("verify ch02_tip_rust", True, ("Verdict", "exit status 132")),
    "ch02_rust": Case("verify ch02_rust", True, ("Verdict", "exit status 0")),
    "ch02_moved": Case("verify ch02_moved", True, ("Verdict", "nobody to pay")),
    "ch02_unchecked": Case("prove refused/ch02_unchecked", False, ("goal divide-share-requires",)),
    "ch07_average": Case("verify ch07_average", True, ("Verdict", "150")),
    "ch07_average_refused": Case("prove refused/ch07_average", False, ("goal overflow_add-result",)),
    "ch07_borrows": Case("verify ch07_borrows", True, ("Verdict", "true")),
    "ch07_last": Case("verify ch07_last", True, ("Verdict", "[334, 333, 433]")),
    "ch07_end": Case("prove refused/ch07_end", False, ("goal returns", "end-value")),
    "ch07_future": Case("prove refused/ch07_future", False, ("can't read a parameter's `new`",)),
    "ch07_till": Case("verify ch07_till", True, ("Verdict", "250")),
    "ch07_fields": Case("prove refused/ch07_fields", False, ("goal returns",)),
    "ch07_two_tills": Case("verify ch07_two_tills", True, ("Verdict", "200")),
    "ch07_count": Case("prove refused/ch07_count", False, ("goal returns",)),
    "ch07_compare": Case("prove refused/ch07_compare", False, ("projects from a record",)),
    "ch07_buffers": Case("verify ch07_buffers", True, ("Verdict", "0 and 1000")),
    "ch07_cells": Case("verify ch07_cells", True, ("Verdict", "2")),
    "ch08_operators": Case("verify ch08_operators", True, ("Verdict", "2850 150 950")),
    "ch08_operators_goals": Case("goals refused/ch08_operators", False, ("overflow_shl-result",)),
    "ch08_operators_refused": Case("prove refused/ch08_operators", False, ("found 6 errors",)),
    "ch08_halves": Case("verify ch08_halves", True, ("Verdict", "1001")),
    "ch08_halves_goals": Case("goals ch08_halves", False, ("goal overflow_sub-rest",)),
    "ch08_price": Case("verify ch08_price", True, ("Verdict", "Some(1100) None")),
    "ch08_silent": Case("prove refused/ch08_silent", False, ("goal returns",)),
    "ch08_calls": Case("verify ch08_calls", True, ("Verdict", "998")),
    "ch08_forever": Case("prove ch08_forever", True),
    "ch08_forever_refused": Case("prove refused/ch08_forever", False,
                                 ("goal loop-smaller", "goal panic!abort-allowed")),
    "ch08_drafts": Case("verify ch08_drafts", True, ("Verdict", "(501, 500)")),
    "ch08_drafts_refused": Case("prove refused/ch08_drafts", False, ("found 5 errors",)),
    "ch09_receipt": Case("verify ch09_receipt", True, ("Verdict", "1730")),
    "ch09_half": Case("prove refused/ch09_half", False,
                      ("goal invariant_of-receipt", "found 2 errors")),
    "ch09_early": Case("prove refused/ch09_early", False,
                       ("goal invariant_of-receipt, line 22", "found 1 error")),
    "ch09_spike": Case("verify ch09_spike", True, ("Verdict", "9 17")),
    "ch09_ghosts": Case("verify ch09_ghosts", True, ("Verdict", "size of a voucher: 4")),
    "ch09_order": Case("verify ch09_order", True, ("Verdict", "20:30 table 1")),
    "ch09_unlawful": Case("prove refused/ch09_unlawful", False,
                          ("impl-Ord-for-Wine-total", "found 4 errors")),
    "ch09_priced": Case("verify ch09_priced", True, ("Verdict", "2750")),
    "ch09_priced_refused": Case("prove refused/ch09_priced", False, ("goal overflow_add-result",)),
    "ch09_closures": Case("verify ch09_closures", True, ("Verdict", "1450")),
    "ch10_voucher": Case("verify ch10_voucher", True, ("Verdict", "5000")),
    "ch10_lost": Case("prove refused/ch10_lost", False,
                      ("would lose a value", "found 5 errors")),
    "ch10_sale": Case("verify ch10_sale", True, ("Verdict", "false 2750")),
    "ch10_sale_refused": Case("prove refused/ch10_sale", False, ("can't be dropped is lost here",)),
    "ch10_drawer": Case("verify ch10_drawer", True, ("Verdict", "void: 1")),
    "ch10_generic": Case("prove refused/ch10_generic", False, ("found 3 errors",)),
    "ch10_leak": Case("verify ch10_leak", True, ("Verdict", "nothing left")),
    "ch11_coins": Case("verify ch11_coins", True, ("Verdict", "(8, 130)")),
    "ch11_coins_refused": Case("prove refused/ch11_coins", False,
                               ("goal returns-clause-all", "goal loop-left-preserved",
                                "goal loop-left-init", "goal loop-left-smaller", "found 4 errors")),
    "ch11_total": Case("verify ch11_total", True, ("Verdict", "2080 2080")),
    "ch11_recursion": Case("verify ch11_recursion", True, ("Verdict", "10 10")),
    "ch11_recursion_refused": Case("prove refused/ch11_recursion", False, ("needs a size",)),
    "ch11_hangs": Case("prove ch11_hangs", True),
    "ch11_collatz": Case("prove refused/ch11_collatz", False, ("goal loop-n-smaller",)),
    "ch11_fuel": Case("prove ch11_fuel", True),
    "ch11_search": Case("verify ch11_search", True, ("Verdict", "Some(3) None")),
    "ch11_search_refused": Case("prove refused/ch11_search", False,
                                ("goal loop-low-smaller", "goal overflow_sub-high",
                                 "found 3 errors")),
    "ch12_operations": Case("verify /work/rattle/rattle/tests/programs/operations", True,
                            ("Verdict", "exit status 7")),
    "ch13_drawer": Case("prove ch13_drawer", True),
    "ch13_drawer_refused": Case("prove refused/ch13_drawer", False, ("goal invariant_of",)),
    "ch13_gap": Case("prove refused/ch13_gap", False, ("goal returns", "overflow_add-lock")),
    "ch13_doors": Case("verify ch13_doors", True, ("Verdict", "100 guests")),
    "ch13_two_steps": Case("prove refused/ch13_two_steps", False, ("goal invariant_of-evening",)),
    "ch13_levels": Case("verify ch13_levels", True, ("Verdict", "exit status 7")),
    "ch13_levels_refused": Case("prove refused/ch13_levels", False,
                                ("locks in order of falling level", "found 2 errors")),
    "ch13_quiet": Case("prove ch13_quiet", True),
    "ch13_quiet_refused": Case("prove refused/ch13_quiet", False, ("may do any IO",)),
    "ch13_limit": Case("prove refused/ch13_limit", False, ("goal to_vec-allowed",)),
    "ch13_print": Case("verify ch13_print", True, ("Verdict", "480")),
    "ch13_board": Case("prove ch13_board", True),
    "ch16_split": Case("prove ch16_split", True),
    "ch16_split_goals": Case("goals ch16_split", False, ("goal overflow_add-shares",)),
    "ch16_split_left": Case("left ch16_split", False, ("goal loop-i-preserved",)),
    "ch16_bill": Case("verify ch16_bill", True, ("Verdict", "exit status 0")),
    "ch16_naive": Case("prove refused/ch16_naive", False, ("goal returns-clause-fair",)),
    "ch16_no_limit": Case("prove refused/ch16_no_limit", False, ("goal cast-guests",)),
    "ch20_drawer": Case("gate.sh ch20_drawer", True, ("Verdict", "Some(3)", "None")),
    "ch20_try01": Case("gate.sh refused/ch20_try01", False, ("goal overflow_add-total",)),
    "ch20_try03": Case("gate.sh refused/ch20_try03", False, ("goal loop-p-preserved",)),
    "ch20_try11": Case("gate.sh refused/ch20_try11", False, ("write the line `unfolding sum`",)),
    "ch20_try12": Case("gate.sh ch20_try12", True, ("Verdict", "Some(3)", "None")),
    "ch20_half": Case("gate.sh refused/ch20_half", False, ("goal returns-clause-never",)),
    "ch20_half_alone": Case("prove refused/ch20_half", True),
    "ch20_requires": Case("gate.sh refused/ch20_requires", False,
                          ("goal payments_until_full-requires",)),
    "ch20_requires_alone": Case("prove refused/ch20_requires", True),
    "ch20_own_name": Case("gate.sh refused/ch20_own_name", False,
                          ("goal returns-clause-never",)),
    "ch20_own_name_alone": Case("prove refused/ch20_own_name", True),
    "ch20_forever": Case("gate.sh refused/ch20_forever", False,
                         ("goal payments_until_full-ends",)),
    "ch20_forever_alone": Case("prove refused/ch20_forever", True),
    "ch20_axiom": Case("gate.sh refused/ch20_axiom", False, ("this rests on the axiom",)),
    "ch21_till": Case("prove ch21_till", True),
    "ch21_till_goals": Case("goals ch21_till", False, ("goal overflow_sub-cash",)),
    "ch21_till_left": Case("left ch21_till", False, ("goal returns-clause-no_cent_lost",)),
    "ch21_first_invariant": Case("prove refused/ch21_first_invariant", False,
                                 ("goal overflow_add-result",)),
    "ch21_mutants": Case("mutants.sh ch21_till", False, ("SURVIVES a day may be dropped",)),
    "ch21_day": Case("verify ch21_day", True, ("Verdict", "exit status 0")),
    "ch21_wrong_day": Case("verify ch21_day wrong_day.txt", True, ("Verdict", "exit status 1")),
    "appb_corners": Case("verify appb_corners", True, ("Verdict", "150 -2 7", "false true")),
    "appb_float": Case("prove refused/appb_float", False, ("goal not_nan_div-result",)),
}
RATTLE_CONTAINER = "rattle-book-rattle"


def run_rattle(only: str | None, bless: bool) -> Iterator[Result]:
    cases = {name: case for name, case in CRATES.items() if selected(name, only)}
    if not cases:
        return
    box = Box.running(RATTLE_CONTAINER)
    if not box:
        print(f"skip rattle        {len(cases)} cases: the container {RATTLE_CONTAINER} is not "
              "running (docker/README.md)", flush=True)
        return
    with ThreadPoolExecutor(3) as pool:
        yield from pool.map(
            lambda name: check_case("rattle", name, cases[name], box, RATTLE, bless), cases)


# ------------------------------------------------------------------ snapshots without a source

def orphans() -> Iterator[Result]:
    for folder, suffix, sources, source_suffix in [
        (OUTPUT, ".txt", RUST / "examples", ".rs"),
        (COMPILE_FAIL, ".stderr", COMPILE_FAIL, ".rs"),
        (MESSAGES, ".txt", MESSAGES / "src", ".antt"),
    ]:
        for snapshot in sorted(folder.glob(f"*{suffix}")):
            if not (sources / f"{snapshot.stem}{source_suffix}").exists():
                yield Result("snapshot", snapshot.name, False, "nothing produces it: delete it")
    for folder, cases in [(VERIFIERS, VERIFIED), (RATTLE, CRATES)]:
        for snapshot in sorted((folder / "output").glob("*.txt")):
            if snapshot.stem not in cases:
                yield Result("snapshot", snapshot.name, False, "nothing produces it: delete it")


def report(result: Result) -> Result:
    status = "ok  " if result.ok else "FAIL"
    note = f" ({result.detail})" if result.ok and result.detail else ""
    print(f"{status} {result.kind:<13} {result.name:<34} {result.seconds:5.1f}s{note}", flush=True)
    if not result.ok and result.detail:
        print("     " + result.detail.replace("\n", "\n     "), flush=True)
    return result


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--only", help="a chapter (ch03), an appendix (appc) or a name's start")
    parser.add_argument("--kind", nargs="+", choices=KINDS, default=KINDS)
    parser.add_argument("--bless", action="store_true", help="rewrite the snapshots")
    parser.add_argument("--platform", help="run AnTT in the image of this platform")
    args = parser.parse_args()

    runs: list[Callable[[], Iterator[Result]]] = []
    if "rust" in args.kind:
        runs.append(lambda: run_rust(args.only, args.bless))
    if "compile-fail" in args.kind:
        runs.append(lambda: run_compile_fail(args.only, args.bless))
    if "lean" in args.kind:
        runs.append(lambda: run_lean(args.only, args.bless))

    box = None
    if {"antt", "antt-message"} & set(args.kind):
        box = antt_box(args.platform)
        if "antt" in args.kind:
            runs.append(lambda: run_antt(box, args.only, args.bless))
        if "antt-message" in args.kind:
            runs.append(lambda: run_antt_messages(box, args.only, args.bless))
    if "verifier" in args.kind:
        runs.append(lambda: run_verifiers(args.only, args.bless))
    if "rattle" in args.kind:
        runs.append(lambda: run_rattle(args.only, args.bless))
    if not args.only:
        runs.append(orphans)

    try:
        with ThreadPoolExecutor(len(runs) or 1) as pool:
            batches = pool.map(lambda run: [report(result) for result in run()], runs)
            results = [result for batch in batches for result in batch]
    finally:
        if box:
            box.close()

    if not results:
        print(f"nothing matches --only {args.only}")
    failed = sum(not result.ok for result in results)
    print(f"\n{len(results) - failed} passed, {failed} failed")
    return 1 if failed or not results else 0


if __name__ == "__main__":
    sys.exit(main())
