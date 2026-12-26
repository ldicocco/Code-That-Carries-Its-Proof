"""Where the book keeps its files, and the facts every tool needs.

    README.md            the book's page: contents (generated) and how to run the code
    book/src/            chapter sources, part introductions and SUMMARY.md
    book/chapters/       generated: one .md per written chapter, code included
    book/diagrams/       Graphviz sources of the diagrams; images/ has the rendered SVGs
    sketches/src/        one sketch per chapter; the PDF typesets it until the chapter exists
    code/antt/           an AnTT project (one library, one module per chapter)
    code/lean/           a Lake project without Mathlib
    code/rust/           a Cargo workspace (standard library only)
    code/rattle/         a Bazel module that uses the pinned Rattle checkout
    docker/              the images that run all of it
"""

from __future__ import annotations

import re
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TOOLS = ROOT / "tools"

# Also in tools/typst/book.typ, which typesets them.
TITLE = "Code That Carries Its Proof"
SUBTITLE = "Dependent Types, Contracts and Proofs for Code Written by Machines"
SLUG = "Code-That-Carries-Its-Proof"

README = ROOT / "README.md"
BOOK = ROOT / "book"
SRC = BOOK / "src"
CHAPTERS = BOOK / "chapters"
DIAGRAMS = BOOK / "diagrams"
IMAGES = BOOK / "images"
BUILD = BOOK / ".build"
PDF = BOOK / f"{SLUG}.pdf"
SKETCHES = ROOT / "sketches" / "src"

CODE = ROOT / "code"
ANTT = CODE / "antt"
LEAN = CODE / "lean"
RUST = CODE / "rust"
RATTLE = CODE / "rattle"
VERIFIERS = CODE / "verifiers"
DOCKERFILE = ROOT / "docker" / "Dockerfile"


def rattle_revision() -> str:
    """The Rattle commit that docker/Dockerfile pins, shortened."""
    m = re.search(r"^ARG RATTLE_REV=([0-9a-f]{40})$", DOCKERFILE.read_text(), re.M)
    return m.group(1)[:7] if m else "?"


def lean_version() -> str:
    return (LEAN / "lean-toolchain").read_text().strip().rsplit(":", 1)[-1].removeprefix("v")


def rust_version() -> str:
    """`1.100` from the toolchain file's `1.100.1`."""
    channel = tomllib.loads((RUST / "rust-toolchain.toml").read_text())["toolchain"]["channel"]
    return ".".join(channel.split(".")[:2])
