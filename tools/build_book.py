#!/usr/bin/env python3
"""Build tool for the book (adapted from *Types, Proofs and Ownership*).

Sub-commands
    check [FILES...]   validate includes and the anchors of included files, image
                       links, unsupported TeX, balanced display math, code fences,
                       heading levels, status lines and "Chapter N"/"Appendix X"
                       references (default: book/src and sketches/src)
    md                 expand includes -> book/chapters/NN-slug.md (numbered titles)
    diagrams           render book/diagrams/*.dot -> book/images/*.svg
    pdf [--only SLUG]  the full book PDF (pandoc -> Typst, see pdf_build.py), with the
                       sketch of every chapter not written yet; with --only, a preview
                       of one chapter, sketch or appendix in book/.build/
    all                diagrams + md + readme + pdf
    readme             refresh the table of contents in README.md

Markdown sources live in book/src and use mdBook-style includes:
    {{#include ../../code/antt/src/Ch05.antt:anchor}}
    {{#include ../../code/lean/Book/Ch05/Families.lean:anchor}}
    {{#include ../../code/rattle/ch16_split/src/lib.rt:anchor}}
    {{#include ../../code/rust/examples/ch19_pattern.rs}}
    {{#include ../../code/rattle/output/ch16_bill.txt:1:3}}       lines 1 to 3
Anchors are delimited by `// ANCHOR: name` / `// ANCHOR_END: name` lines in Rust and
Rattle, and by `-- ANCHOR: name` / `-- ANCHOR_END: name` lines in Lean and AnTT.

A written chapter or appendix starts with a status line,
    <!-- verified: rattle 3237c14 -->   every listing was run at that revision
    <!-- draft: rattle 3237c14 -->      some listing or claim was not run yet
and a draft says in its text what is missing (tools/AUTHORING.md, section 2).
"""

from __future__ import annotations

import argparse
import re
import shutil
import subprocess
import sys
import textwrap
from dataclasses import dataclass
from pathlib import Path

import book
from book import DIAGRAMS, IMAGES, ROOT, SRC, TOOLS
from book import CHAPTERS as OUT

INCLUDE_RE = re.compile(r"\{\{#include\s+([^}\s]+)\s*\}\}")
ANCHOR_RE = re.compile(r"^\s*(?://|#|--|/\*)\s*ANCHOR(_END)?:\s*([A-Za-z0-9_\-']+)")
HARNESS_RE = re.compile(r"^\s*(?://|--|#)\s*harness:")
IMAGE_RE = re.compile(r"!\[[^\]]*\]\(([^)\s]+)(?:\s+\"[^\"]*\")?\)")
FENCE_RE = re.compile(r"^(\s*)(`{3,}|~{3,})(.*)$")
STATUS_RE = re.compile(r"^<!--\s*(verified|draft):\s*rattle\s+([0-9a-f]{7})\s*-->$")

# TeX commands that pandoc cannot convert to Typst, with the replacement to use.
FORBIDDEN_TEX = {
    "\\textsc": "\\textsf{...}",
    "\\parr": "the Unicode character \u214b",
    "\\begin{prooftree}": "nested \\dfrac{...}{...}",
    "\\inferrule": "\\dfrac{premises}{conclusion}\\;\\textsf{Name}",
    "\\atop": "\\dfrac or a sequent written on one line",
}
# Characters the PDF fonts cannot render (none at the moment: the code font
# falls back to New Computer Modern Math for symbols such as Mathlib's identity).
FORBIDDEN_CHARS: dict[str, str] = {}


# --------------------------------------------------------------------------------------
# Book structure
# --------------------------------------------------------------------------------------

@dataclass
class Entry:
    kind: str          # "preface" | "chapter" | "appendix" | "part"
    file: str | None   # source file name in book/src (None for parts)
    title: str         # part title, or fallback chapter title
    label: str = ""    # "1", "2", ..., "A", "B", ...
    part_intro: str | None = None  # source file for a part introduction page


def written(entry: Entry) -> bool:
    return entry.file is not None and (SRC / entry.file).exists()


def sketched(entry: Entry) -> bool:
    return entry.file is not None and (book.SKETCHES / entry.file).exists()


def status(entry: Entry) -> str:
    """`verified`, `draft`, `sketch` or `planned`."""
    if written(entry):
        first = (SRC / entry.file).read_text().split("\n", 1)[0]
        m = STATUS_RE.match(first)
        return m.group(1) if m else "written"
    return "sketch" if sketched(entry) else "planned"


def read_summary() -> list[Entry]:
    """Parse book/src/SUMMARY.md (mdBook format) into an ordered list of entries."""
    summary = SRC / "SUMMARY.md"
    entries: list[Entry] = []
    chapter_no = 0
    appendix_no = 0
    in_appendix = False
    for raw in summary.read_text().splitlines():
        line = raw.strip()
        if not line or line == "# Summary":
            continue
        m_part = re.match(r"^#\s+(.*)$", line)
        if m_part:
            title = m_part.group(1).strip()
            in_appendix = title.lower().startswith("appendi")
            entries.append(Entry("part", None, title))
            continue
        m_link = re.match(r"^(?:[-*]\s+)?\[(.*?)\]\((.*?)\)\s*$", line)
        if not m_link:
            continue
        title, file = m_link.group(1), m_link.group(2)
        if file.startswith("part-"):
            # Part introduction text attached to the preceding part heading.
            if entries and entries[-1].kind == "part":
                entries[-1].part_intro = file
            continue
        if not line.startswith(("-", "*")):
            entries.append(Entry("preface", file, title))
        elif in_appendix:
            label = chr(ord("A") + appendix_no)
            appendix_no += 1
            entries.append(Entry("appendix", file, title, label))
        else:
            chapter_no += 1
            entries.append(Entry("chapter", file, title, str(chapter_no)))
    return entries


# --------------------------------------------------------------------------------------
# Include expansion
# --------------------------------------------------------------------------------------

class IncludeError(Exception):
    pass


def extract(path: Path, selector: str | None) -> str:
    if not path.exists():
        raise IncludeError(f"included file not found: {path}")
    lines = path.read_text().splitlines()
    if selector is None:
        body = lines
    elif re.fullmatch(r"\d*:\d*", selector):
        a, b = selector.split(":")
        start = int(a) - 1 if a else 0
        end = int(b) if b else len(lines)
        body = lines[start:end]
    elif re.fullmatch(r"\d+", selector):
        # A single line, as in mdBook (`N:` selects from line N to the end).
        body = lines[int(selector) - 1:int(selector)]
    else:
        body, inside, found = [], False, False
        for ln in lines:
            m = ANCHOR_RE.match(ln)
            if m and m.group(2) == selector:
                if m.group(1):  # END
                    inside = False
                else:
                    inside, found = True, True
                continue
            if inside:
                body.append(ln)
        if not found:
            raise IncludeError(f"anchor '{selector}' not found in {path}")
        if inside:
            raise IncludeError(f"anchor '{selector}' has no ANCHOR_END in {path}")
    body = [ln for ln in body if not ANCHOR_RE.match(ln) and not HARNESS_RE.match(ln)]
    # Trim leading/trailing blank lines, then dedent.
    while body and not body[0].strip():
        body.pop(0)
    while body and not body[-1].strip():
        body.pop()
    return textwrap.dedent("\n".join(body))


def expand_includes(md_path: Path, text: str) -> str:
    def repl(m: re.Match) -> str:
        spec = m.group(1)
        parts = spec.split(":", 1)
        file_part = parts[0]
        selector = parts[1] if len(parts) > 1 else None
        target = (md_path.parent / file_part).resolve()
        return extract(target, selector)

    return INCLUDE_RE.sub(repl, text)


def normalize_fences(text: str) -> str:
    """Reduce every fence's info string to a language highlighters know:
    `rust,ignore` -> `rust`, `lean,ignore` -> `lean`; `console`, `shell`, `bash`,
    `zsh` -> `sh`."""
    out = []
    for ln in text.splitlines():
        m = FENCE_RE.match(ln)
        if m and m.group(3).strip():
            info = m.group(3).strip()
            lang = info.split(",")[0].split()[0]
            if lang in ("console", "shell", "bash", "zsh"):
                lang = "sh"
            ln = f"{m.group(1)}{m.group(2)}{lang}"
        out.append(ln)
    return "\n".join(out) + ("\n" if text.endswith("\n") else "")


def split_code(text: str) -> tuple[list[str], bool]:
    """The lines outside fenced code blocks, and whether a block is left open.

    A block closes only with a fence of the same character that is at least as
    long as the opening one and has no info string (as in CommonMark), so a
    ```` block may show ``` lines.
    """
    prose: list[str] = []
    opening: str | None = None
    for ln in text.splitlines():
        m = FENCE_RE.match(ln)
        if opening is None:
            if m:
                opening = m.group(2)
            else:
                prose.append(ln)
        elif (m and m.group(2)[0] == opening[0] and len(m.group(2)) >= len(opening)
              and not m.group(3).strip()):
            opening = None
    return prose, opening is not None


# --------------------------------------------------------------------------------------
# check
# --------------------------------------------------------------------------------------

# "Chapter 7", "Chapters 21–29", "Chapters 1, 3 and 5": every number must name a
# chapter that exists. Likewise "Appendix C".
CHAPTER_REF_RE = re.compile(r"\bChapters?\s+(\d+(?:(?:\s*[–,-]\s*|\s+(?:and|or|to)\s+)\d+)*)")
APPENDIX_REF_RE = re.compile(r"\bAppendix\s+([A-Z])\b")
# "TPO, Chapter 31", "TPO's Chapters 26 to 29": the other book, *Types, Proofs and Ownership*.
OTHER_BOOK_RE = re.compile(r"\bTPO(?:,|'s)?\s+(?:Chapters?\s+[\d–, andto-]*\d|Appendix\s+[A-Z])")


def anchor_problems(path: Path) -> list[str]:
    """Anchors that are opened twice, closed twice, or never closed. An include of
    a duplicated anchor would silently concatenate both regions."""
    problems: list[str] = []
    opened: set[str] = set()
    closed: set[str] = set()
    for ln in path.read_text().splitlines():
        m = ANCHOR_RE.match(ln)
        if not m:
            continue
        name = m.group(2)
        if m.group(1):  # END
            if name not in opened:
                problems.append(f"ANCHOR_END: {name} comes before any ANCHOR: {name}")
            elif name in closed:
                problems.append(f"anchor '{name}' is closed twice")
            closed.add(name)
        else:
            if name in opened:
                problems.append(f"anchor '{name}' is defined twice")
            opened.add(name)
    problems += [f"anchor '{n}' has no ANCHOR_END" for n in sorted(opened - closed)]
    return problems


def reference_problems(prose: str, chapters: int, appendices: set[str]) -> list[str]:
    problems = []
    prose = OTHER_BOOK_RE.sub("", prose)
    for m in CHAPTER_REF_RE.finditer(prose):
        for n in map(int, re.findall(r"\d+", m.group(1))):
            if not 1 <= n <= chapters:
                problems.append(f"reference to a chapter that does not exist: {m.group(0)!r}")
    for m in APPENDIX_REF_RE.finditer(prose):
        if m.group(1) not in appendices:
            problems.append(f"reference to an appendix that does not exist: {m.group(0)!r}")
    return problems


def check_file(md: Path, entries: list[Entry]) -> list[str]:
    errors: list[str] = []
    text = md.read_text()
    targets: set[Path] = set()
    for m in INCLUDE_RE.finditer(text):
        spec = m.group(1)
        parts = spec.split(":", 1)
        target = (md.parent / parts[0]).resolve()
        targets.add(target)
        try:
            content = extract(target, parts[1] if len(parts) > 1 else None)
            if not content.strip():
                errors.append(f"{md.name}: include '{spec}' is empty")
        except IncludeError as e:
            errors.append(f"{md.name}: {e}")
    for target in sorted(t for t in targets if t.exists()):
        rel = target.relative_to(ROOT) if target.is_relative_to(ROOT) else target
        errors += [f"{md.name}: {rel}: {p}" for p in anchor_problems(target)]
    for m in re.finditer(r"!\[([^\]]*)\]\(", text):
        if re.search(r"<[A-Za-z/]", m.group(1)):
            errors.append(f"{md.name}: image caption contains '<...>', which the PDF "
                          f"drops as HTML: {m.group(1)[:60]!r} (use backticks or reword)")
    for m in IMAGE_RE.finditer(text):
        ref = m.group(1)
        if re.match(r"^[a-z]+://", ref):
            continue
        p = (md.parent / ref).resolve()
        if not p.exists():
            dot = DIAGRAMS / (p.stem + ".dot")
            if p.suffix == ".svg" and p.parent == IMAGES and dot.exists():
                continue  # rendered at build time
            errors.append(f"{md.name}: image not found: {ref}")
    if md.parent == SRC and re.match(r"^(\d\d|[A-Z])-", md.name) and not md.name.startswith("00-"):
        m = STATUS_RE.match(text.split("\n", 1)[0])
        if not m:
            errors.append(f"{md.name}: the first line must be <!-- verified: rattle REV --> or "
                          f"<!-- draft: rattle REV -->")
        elif m.group(2) != book.rattle_revision():
            errors.append(f"{md.name}: checked at {m.group(2)}, but docker/Dockerfile pins "
                          f"{book.rattle_revision()}")
    expanded = text
    try:
        expanded = expand_includes(md, text)
    except IncludeError:
        pass
    prose_lines, unclosed = split_code(text)
    prose = "\n".join(prose_lines)
    for cmd, fix in FORBIDDEN_TEX.items():
        if cmd in prose:
            errors.append(f"{md.name}: unsupported TeX command {cmd} (use {fix})")
    for ch, fix in FORBIDDEN_CHARS.items():
        if ch in expanded:
            errors.append(f"{md.name}: character U+{ord(ch):04X} has no glyph in the PDF ({fix})")
    if unclosed:
        errors.append(f"{md.name}: a code block is never closed")
    h1 = len(re.findall(r"^# ", prose, re.M))
    if h1 == 0:
        errors.append(f"{md.name}: missing H1 title")
    elif h1 > 1:
        errors.append(f"{md.name}: more than one H1 heading")
    for h in re.findall(r"^#{5,} .*$", prose, re.M):
        errors.append(f"{md.name}: heading deeper than H4: {h[:60]!r}")
    if sum(1 for ln in prose_lines if ln.strip() == "$$") % 2:
        errors.append(f"{md.name}: unbalanced display math (a '$$' line has no partner)")
    chapters = sum(1 for e in entries if e.kind == "chapter")
    appendices = {e.label for e in entries if e.kind == "appendix"}
    errors += [f"{md.name}: {p}" for p in reference_problems(prose, chapters, appendices)]
    return errors


def check_summary() -> list[str]:
    """Every entry of SUMMARY.md has a source, or a sketch until it is written."""
    errors = []
    for e in read_summary():
        if e.part_intro and not (SRC / e.part_intro).exists():
            errors.append(f"SUMMARY.md: linked file not found: {e.part_intro}")
        if e.file and not written(e) and not sketched(e):
            errors.append(f"SUMMARY.md: {e.file} has neither a source nor a sketch")
    return errors


def cmd_check(files: list[str]) -> int:
    paths = ([Path(f).resolve() for f in files] if files
             else sorted(SRC.glob("*.md")) + sorted(book.SKETCHES.glob("*.md")))
    # SUMMARY.md and the part introductions are not chapters (no H1, no includes).
    paths = [p for p in paths if p.name != "SUMMARY.md" and not p.name.startswith("part-")]
    errors: list[str] = [] if files else check_summary()
    entries = read_summary()
    for p in paths:
        if not p.exists():
            errors.append(f"file not found: {p}")
            continue
        errors += check_file(p, entries)
    for e in errors:
        print("error:", e)
    print(f"checked {len(paths)} file(s): {len(errors)} error(s)")
    return 1 if errors else 0


# --------------------------------------------------------------------------------------
# md
# --------------------------------------------------------------------------------------

def numbered_title(entry: Entry, text: str) -> str:
    def fix(m: re.Match) -> str:
        title = m.group(1).strip()
        if entry.kind == "chapter":
            return f"# Chapter {entry.label} · {title}"
        if entry.kind == "appendix":
            return f"# Appendix {entry.label} · {title}"
        return f"# {title}"

    return re.sub(r"^# (.*)$", fix, text, count=1, flags=re.M)


def render_md(entry: Entry) -> str:
    src = SRC / entry.file
    text = src.read_text()
    text = expand_includes(src, text)
    text = normalize_fences(text)
    return numbered_title(entry, text)


def out_name(entry: Entry) -> str:
    return Path(entry.file).name


def cmd_md() -> int:
    OUT.mkdir(parents=True, exist_ok=True)
    entries = read_summary()
    n = 0
    for e in entries:
        if e.kind == "part" or not written(e):
            continue
        (OUT / out_name(e)).write_text(render_md(e))
        n += 1
    print(f"wrote {n} chapter file(s) to {OUT.relative_to(ROOT)}")
    return 0


# --------------------------------------------------------------------------------------
# diagrams
# --------------------------------------------------------------------------------------

# Diagram labels are rendered with one font that has Latin, Greek and the math
# symbols the book uses (⊢ ⊗ ⊸ ⟶ ≅ λ τ ...). The PDF's SVG renderer picks a single
# font per label and falls back to an empty-box font when a glyph is missing, so a
# font with partial coverage (Helvetica) would ruin any label with a symbol in it.
# The sources keep `fontname="Helvetica"`; the substitution happens here.
DIAGRAM_FONT = "STIX Two Math"


def render_diagram(dot: Path, svg: Path) -> None:
    source = re.sub(r'fontname\s*=\s*"[^"]*"', f'fontname="{DIAGRAM_FONT}"', dot.read_text())
    res = subprocess.run(["dot", "-Tsvg"], input=source, capture_output=True, text=True)
    if res.returncode != 0:
        raise SystemExit(f"dot failed on {dot.name}:\n{res.stderr}")
    out = res.stdout.replace(f'font-family="{DIAGRAM_FONT}"', f'font-family="{DIAGRAM_FONT},serif"')
    svg.write_text(out)


def cmd_diagrams() -> int:
    IMAGES.mkdir(parents=True, exist_ok=True)
    n = 0
    for dot in sorted(DIAGRAMS.glob("*.dot")):
        svg = IMAGES / (dot.stem + ".svg")
        if (svg.exists() and svg.stat().st_mtime >= dot.stat().st_mtime
                and DIAGRAM_FONT in svg.read_text()):
            continue
        render_diagram(dot, svg)
        n += 1
    print(f"rendered {n} diagram(s)")
    return 0


# --------------------------------------------------------------------------------------
# readme
# --------------------------------------------------------------------------------------

README_START = "<!-- toc:start -->"
README_END = "<!-- toc:end -->"


def cmd_readme() -> int:
    """Rewrite the table of contents between the markers in README.md."""
    lines = []
    for e in read_summary():
        if e.kind == "part":
            lines += [f"\n**{e.title}**\n", "| | Chapter | Status |", "|---|---|---|"]
            continue
        folder = "book/chapters" if written(e) else "sketches/src"
        link = f"[{e.title}]({folder}/{Path(e.file).name})"
        lines.append(f"{link}\n" if e.kind == "preface" else f"| {e.label} | {link} | {status(e)} |")
    block = README_START + "\n" + "\n".join(lines).strip("\n") + "\n" + README_END
    text = book.README.read_text()
    a, b = text.index(README_START), text.index(README_END) + len(README_END)
    book.README.write_text(text[:a] + block + text[b:])
    print("updated README.md table of contents")
    return 0


# --------------------------------------------------------------------------------------
# main
# --------------------------------------------------------------------------------------

def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("check")
    c.add_argument("files", nargs="*")
    sub.add_parser("md")
    sub.add_parser("diagrams")
    p = sub.add_parser("pdf")
    p.add_argument("--only", help="preview the chapter, sketch or appendix whose file name starts with this")
    sub.add_parser("all")
    sub.add_parser("readme")
    a = ap.parse_args()
    try:
        if a.cmd == "readme":
            return cmd_readme()
        if a.cmd == "check":
            return cmd_check(a.files)
        if a.cmd == "md":
            return cmd_md()
        if a.cmd == "diagrams":
            return cmd_diagrams()
        if a.cmd in ("pdf", "all"):
            sys.path.insert(0, str(TOOLS))
            import pdf_build  # tools/pdf_build.py

            if a.cmd == "all":
                cmd_diagrams()
                cmd_md()
                cmd_readme()
            return pdf_build.build(read_summary(), only=getattr(a, "only", None))
    except IncludeError as e:
        print(f"error: {e} (run `build_book.py check` for details)", file=sys.stderr)
        return 1
    return 1


if __name__ == "__main__":
    sys.exit(main())
