#!/usr/bin/env python3
"""Literate documentation of a Lean package.

A `.lit.md` file is prose with directives; this script expands it into a `.md` file, splicing in the
Lean source of each named declaration *verbatim*, at the source range Lean itself records
(`scripts/Ranges.lean`). The document therefore cannot drift from the code: a renamed or deleted
declaration fails the build of the doc, and `--check` fails when the output is stale.

Directives (each on a line of its own):

  {{stmt NAME}}   the declaration with its proof elided (`:= ⋯`)
  {{full NAME}}   the declaration in full
  {{decl NAME}}   `full` for definitions, structures, classes and inductives; `stmt` for theorems
                  and instances
  {{example PATH#REGION}}   the lines of the Lean file PATH (relative to the package root) between
                  `-- #region REGION` and `-- #endregion`: a compiled example, quoted as is

The doc comment of a declaration is rendered as prose, followed by its code. Only declarations of
the package itself can be spliced (their sources are looked up under the package root).

Usage: literate.py [--check] [--root DIR] [--src FILE] [--out FILE] [--module M]...
  --root    the package root (default: the parent of this script's directory)
  --src     the literate source, relative to the root (default: doc/core.lit.md)
  --out     the output, relative to the root (default: doc/core.md)
  --module  a module to import when looking up declarations (repeatable; default: AC)
The package is built first. Downstream packages run it as
  python3 .lake/packages/ACCore/scripts/literate.py --root . --src doc/X.lit.md --out doc/X.md --module X
"""
import argparse
import re
import subprocess
import sys
from pathlib import Path

RANGES = Path(__file__).resolve().parent / "Ranges.lean"
DIRECTIVE = re.compile(r"^\{\{(stmt|full|decl) ([^\s}]+)\}\}$")
EXAMPLE = re.compile(r"^\{\{example ([^\s#}]+)#([^\s}]+)\}\}$")
OPEN = "([{⟨⦃"
CLOSE = ")]}⟩⦄"
FULL_KINDS = {"def", "abbrev", "structure", "class", "inductive"}


def ranges(names):
    # Source ranges come from the compiled modules, so build first: stale builds give stale lines.
    subprocess.run(["lake", "build"], cwd=ROOT, check=True, capture_output=True)
    out = subprocess.run(
        ["lake", "env", "lean", "--run", str(RANGES), *MODULES],
        input="\n".join(names) + "\n", capture_output=True, text=True, cwd=ROOT, check=True,
    ).stdout
    table = {}
    for line in out.splitlines():
        parts = line.split("\t")
        if len(parts) == 6:
            name, mod, l0, c0, l1, c1 = parts
            table[name] = (mod, int(l0), int(c0), int(l1), int(c1))
        else:
            table[parts[0]] = None
    return table


def source(mod, l0, c0, l1, c1):
    path = ROOT / (mod.replace(".", "/") + ".lean")
    lines = path.read_text().splitlines()
    chunk = lines[l0 - 1 : l1]
    chunk[-1] = chunk[-1][:c1]
    chunk[0] = chunk[0][c0:]
    return path.relative_to(ROOT), "\n".join(chunk)


def example(path, region):
    """The lines of `path` between `-- #region region` and `-- #endregion`."""
    lines = (ROOT / path).read_text().splitlines()
    try:
        start = lines.index(f"-- #region {region}") + 1
        stop = lines.index("-- #endregion", start)
    except ValueError:
        sys.exit(f"literate: no region {region} in {path}")
    return "\n".join(["```lean", *lines[start:stop], "```", f"<sub>{path}:{start + 1}</sub>"])


def split_doc(text):
    """Split a leading `/-- ... -/` doc comment from the code."""
    if text.startswith("/--"):
        end = text.index("-/") + 2
        doc = text[3 : end - 2].strip()
        return doc, text[end:].lstrip("\n")
    return None, text


def kind(code):
    words = re.sub(r"@\[[^\]]*\]", " ", code).split()
    for w in words:
        if w in FULL_KINDS | {"theorem", "lemma", "instance"}:
            return w
    return "def"


def elide(code):
    """Cut a declaration after its signature: at a top-level `:=`, `where`, or match arm."""
    depth = 0
    i = 0
    while i < len(code):
        ch = code[i]
        if ch in OPEN:
            depth += 1
        elif ch in CLOSE:
            depth -= 1
        elif depth == 0:
            if code.startswith(":=", i):
                return code[:i].rstrip() + " := ⋯"
            if re.match(r"\swhere\s*\n", code[i:]):
                return code[:i].rstrip() + " where ⋯"
            m = re.match(r"\n\s*\|", code[i:])
            if m:
                return code[:i].rstrip() + "\n  ⋯"
        i += 1
    return code


def render(mode, name, info):
    path, text = source(*info)
    doc, code = split_doc(text)
    k = kind(code)
    if mode == "decl":
        mode = "full" if k in FULL_KINDS else "stmt"
    if mode == "stmt":
        code = elide(code)
    out = []
    if doc:
        out.append(doc)
        out.append("")
    out.append("```lean")
    out.append(code.rstrip())
    out.append("```")
    out.append(f"<sub>`{name}` — {path}:{info[1]}</sub>")
    return "\n".join(out)


def build():
    lines = SRC.read_text().splitlines()
    wanted = [m.group(2) for l in lines if (m := DIRECTIVE.match(l.strip()))]
    table = ranges(wanted)
    missing = [n for n in wanted if table.get(n) is None]
    if missing:
        sys.exit("literate: unknown declarations: " + ", ".join(missing))
    out = [f"<!-- Generated by scripts/literate.py from {SRC.relative_to(ROOT)}. Do not edit. -->", ""]
    for l in lines:
        if m := DIRECTIVE.match(l.strip()):
            out.append(render(m.group(1), m.group(2), table[m.group(2)]))
        elif m := EXAMPLE.match(l.strip()):
            out.append(example(m.group(1), m.group(2)))
        else:
            out.append(l)
    return "\n".join(out) + "\n"


def main():
    global ROOT, SRC, OUT, MODULES
    ap = argparse.ArgumentParser(description="Expand a literate Markdown file against Lean sources.")
    ap.add_argument("--check", action="store_true", help="fail if the output is stale")
    ap.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent)
    ap.add_argument("--src", default="doc/core.lit.md")
    ap.add_argument("--out", default="doc/core.md")
    ap.add_argument("--module", action="append", dest="modules")
    args = ap.parse_args()
    ROOT = args.root.resolve()
    SRC, OUT = ROOT / args.src, ROOT / args.out
    MODULES = args.modules or ["AC"]
    text = build()
    if args.check:
        if not OUT.exists() or OUT.read_text() != text:
            sys.exit(f"literate: {args.out} is stale; run scripts/literate.py")
        print(f"literate: {args.out} is up to date")
    else:
        OUT.write_text(text)
        print(f"literate: wrote {OUT.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
