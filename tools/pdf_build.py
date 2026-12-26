"""PDF generation for the book (called from tools/build_book.py).

Pipeline per chapter:
    book/src/NN-x.md --(expand includes)--> book/.build/NN-x.md
                     --(pandoc + tools/pandoc/filters.lua)--> book/.build/NN-x.typ
and the whole book is assembled from those Typst fragments (typst +
tools/typst/book.typ) into the one PDF that is kept. Adapted from *Types, Proofs and
Ownership*; the sketches come from *Server-First Rust*.

A chapter that is not written yet comes from its sketch (sketches/src/NN-x.md): a
notice under its title, "Sketch" next to its number, gray in the contents. So the PDF
always has every chapter, and a chapter replaces its sketch as soon as its source
exists in book/src/.
"""

from __future__ import annotations

import datetime
import re
import shutil
import subprocess
import sys
from pathlib import Path

import book
import build_book as bb

BUILD = book.BUILD
TEMPLATE_IMPORT = '#import "../../tools/typst/book.typ": *'
FRAGMENT_IMPORT = '#import "../../tools/typst/book.typ": callout, learn-box, sketch-notice\n'
FILTER = book.TOOLS / "pandoc" / "filters.lua"


def run(cmd: list[str], cwd: Path | None = None) -> None:
    res = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    if res.returncode != 0:
        sys.stderr.write(res.stdout + res.stderr)
        raise SystemExit(f"command failed: {' '.join(cmd)}")
    if res.stderr.strip():
        # typst/pandoc warnings: show them, they usually point at real problems
        sys.stderr.write(res.stderr)


def to_typst(src_md: Path, stem: str) -> Path:
    """Expand includes and convert one Markdown source into a Typst fragment."""
    text = bb.expand_includes(src_md, src_md.read_text())
    text = bb.normalize_fences(text)
    md = BUILD / f"{stem}.md"
    md.write_text(text)
    typ = BUILD / f"{stem}.typ"
    run(
        [
            "pandoc",
            "-f", "gfm",
            "-t", "typst",
            "--wrap=preserve",
            "--lua-filter", str(FILTER),
            "-M", f"idprefix={stem}-",
            md.name,
            "-o", typ.name,
        ],
        cwd=BUILD,
    )
    # Fragments are `#include`d, and included files do not see the importer's
    # definitions: give each fragment access to the template's blocks.
    body = fix_math(fix_table_alignment(typ.read_text()))
    typ.write_text(FRAGMENT_IMPORT + body)
    return typ


def add_sketch_notice(typ: Path) -> None:
    """Put the "not written yet" notice right under the title."""
    lines = typ.read_text().split("\n")
    for i, ln in enumerate(lines):
        if ln.startswith("= "):
            # pandoc puts the heading's label on the next line: `<id>`.
            labeled = i + 1 < len(lines) and re.fullmatch(r"<.*>\s*", lines[i + 1])
            lines.insert(i + 2 if labeled else i + 1, "#sketch-notice")
            typ.write_text("\n".join(lines))
            return
    raise SystemExit(f"{typ.name}: no title to put the sketch notice under")


def typeset(entry: bb.Entry) -> tuple[Path, bool] | None:
    """The Typst fragment of an entry and whether it is a sketch; None if it has no text."""
    sketch = not bb.written(entry)
    if sketch and not bb.sketched(entry):
        return None
    folder = book.SKETCHES if sketch else book.SRC
    typ = to_typst(folder / entry.file, Path(entry.file).stem)
    if sketch:
        add_sketch_notice(typ)
    return typ, sketch


def fix_table_alignment(typst: str) -> str:
    """Vertically center table cells (pandoc only sets horizontal alignment)."""

    def fix(m):
        items = [x.strip() for x in m.group(1).split(",") if x.strip()]
        items = [("left" if x == "auto" else x) + " + horizon" for x in items]
        return "align: (" + ", ".join(items) + ",)"

    return re.sub(r"align: \(((?:auto|left|center|right|,)+)\)", fix, typst)


def fix_math(typst: str) -> str:
    """Restore the linear-logic "with" connective.

    `&` is an alignment point in Typst math, so the Lua filter replaces `\\&` in TeX
    math with a fullwidth ampersand, which becomes the `amp` symbol here.
    """
    amp = "\uff06"
    # A lone connective ($\mathbin{\&}$) must stay inline: in Typst, spaces just
    # inside both dollars would turn it into display math.
    typst = re.sub(r"\$\s*" + amp + r"\s*\$", "$amp$", typst)
    typst = re.sub(r"(?<=\$)" + amp, "amp med ", typst)
    typst = re.sub(amp + r"(?=\$)", " med amp", typst)
    return typst.replace(amp, " med amp med ")


def compile_typst(main: Path, pdf: Path) -> None:
    run(["typst", "compile", "--root", str(book.ROOT), "--font-path", str(book.BOOK / "fonts"),
         str(main), str(pdf)])


def split_part_title(title: str) -> tuple[str, str]:
    for sep in (" — ", " - ", ": "):
        if sep in title:
            a, b = title.split(sep, 1)
            return a.strip(), b.strip()
    return title.strip(), ""


def typst_str(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def versions() -> str:
    return (f"Rattle {book.rattle_revision()} · Lean {book.lean_version()} · "
            f"Rust {book.rust_version()} (edition 2024)")


def about_page(date: str, entries: list[bb.Entry]) -> str:
    chapters = [e for e in entries if e.kind == "chapter"]
    done = sum(bb.written(e) for e in chapters)
    progress = "" if done == len(chapters) else f"""
This edition is a work in progress: {done} of {len(chapters)} chapters are written. The others
appear as their sketches, marked "Sketch" and listed in gray in the contents. The
appendices grow with the book, and a chapter or appendix marked as a draft says what
was not checked yet.
"""
    return f"""
#page(header: none, footer: none)[
#set text(size: 9pt, fill: muted)
#set par(justify: false)
#v(1fr)
*#book-title* --- #book-subtitle

Copyright © 2026 #book-author

Edition of {date}. The book describes *Rattle* and *AnTT* at commit
`{book.rattle_revision()}` of their repository, *Lean {book.lean_version()}* and *Rust {book.rust_version()}*.
Rattle is a research preview that its authors do not maintain and advise against using
in production.
{progress}
Every listing that claims to work is part of the accompanying `code/` directory and is
included verbatim from it. Outputs, goals and error messages were captured from real
runs in the book's Docker images.

The text of this book and its diagrams are licensed under the Creative Commons
Attribution-NonCommercial-ShareAlike 4.0 International License (CC BY-NC-SA 4.0).
The code, including the excerpts shown in the book, is available under the MIT license
or the Apache License, Version 2.0, at your option. Short excerpts from Rattle's own
repository are marked as such; they are Copyright 2026 Anthropic PBC and licensed under
the Apache License, Version 2.0.

This book is an independent work and is not affiliated with or endorsed by Anthropic,
the Lean FRO or the Rust Foundation.
#v(1cm)
]
"""


def book_main(entries: list[bb.Entry], typs: dict[str, Path], sketches: set[str]) -> Path:
    date = datetime.date.today().strftime("%B %Y")
    lines = [
        TEMPLATE_IMPORT,
        "#show: book-doc",
        f'#title-page("Edition of {date}", versions: {typst_str(versions())})',
        about_page(date, entries),
        "#toc()",
        '#set page(numbering: "i")',
    ]
    main_matter_started = False
    mode = None
    headings = {
        "preface": "#set heading(numbering: none)",
        "chapter": "#set heading(numbering: chapter-numbering, supplement: [Chapter])",
        "appendix": "#set heading(numbering: appendix-numbering, supplement: [Appendix])",
    }
    for e in entries:
        if e.kind == "part":
            if not main_matter_started:
                lines += ['#set page(numbering: "1")', "#counter(page).update(1)"]
                main_matter_started = True
            label, title = split_part_title(e.title)
            stem = Path(e.part_intro).stem if e.part_intro else ""
            intro = f'include "{typs[stem].name}"' if stem in typs else "[]"
            lines.append(f"#part-page({typst_str(label)}, {typst_str(title)}, {intro})")
            continue
        stem = Path(e.file).stem
        if stem not in typs:
            continue
        if mode != e.kind:
            lines.append(headings[e.kind])
            mode = e.kind
        sketch = str(stem in sketches).lower()
        if e.kind == "preface":
            lines.append(f"#sketch-state.update({sketch})")
        else:
            number = int(e.label) if e.kind == "chapter" else ord(e.label) - ord("A") + 1
            lines.append(f"#start-chapter({number}, sketch: {sketch})")
        # Planning and reference tables may break across pages.
        long = stem in sketches or e.kind == "appendix"
        include = f'#include "{typs[stem].name}"'
        lines.append(f"#[#show: long-tables\n{include}]" if long else include)
    main = BUILD / "book.main.typ"
    main.write_text("\n".join(lines) + "\n")
    return main


def preview(entry: bb.Entry, typ: Path, sketch: bool) -> Path:
    number = {"chapter": lambda: int(entry.label), "appendix": lambda: ord(entry.label) - 64}
    main = BUILD / f"{typ.stem}.main.typ"
    main.write_text(
        f"{TEMPLATE_IMPORT}\n"
        f'#show: chapter-doc.with(kind: "{entry.kind}", number: {number.get(entry.kind, lambda: 1)()})\n'
        + ("#sketch-state.update(true)\n" if sketch else "")
        + f'#show: long-tables\n#include "{typ.name}"\n'
    )
    return main


def build(entries: list[bb.Entry], only: str | None = None) -> int:
    for tool in ("pandoc", "typst"):
        if not shutil.which(tool):
            raise SystemExit(f"{tool} is required")
    bb.cmd_diagrams()
    BUILD.mkdir(parents=True, exist_ok=True)

    if only is not None:
        found = [e for e in entries if e.file and e.file.startswith(only)]
        for e in found:
            if result := typeset(e):
                pdf = BUILD / f"{result[0].stem}.pdf"
                compile_typst(preview(e, *result), pdf)
                print(f"preview: {pdf.relative_to(book.ROOT)}" + (" (sketch)" if result[1] else ""))
        return 0 if found else 1

    typs: dict[str, Path] = {}
    sketches: set[str] = set()
    for e in entries:
        if e.kind == "part":
            if e.part_intro and (book.SRC / e.part_intro).exists():
                stem = Path(e.part_intro).stem
                typs[stem] = to_typst(book.SRC / e.part_intro, stem)
        elif result := typeset(e):
            typs[result[0].stem] = result[0]
            if result[1]:
                sketches.add(result[0].stem)
    compile_typst(book_main(entries, typs, sketches), book.PDF)
    chapters = [e for e in entries if e.kind == "chapter"]
    done = sum(bb.written(e) for e in chapters)
    print(f"pdf: {book.PDF.relative_to(book.ROOT)} ({done} chapters written, {len(chapters) - done} sketched)")
    return 0
