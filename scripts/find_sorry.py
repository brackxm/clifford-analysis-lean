#!/usr/bin/env python3
"""Find `sorry`, `sorryAx` and `admit` in the *code* of the Lean sources.

A plain `grep -w` over the sources also matches prose: on 2026-10-07 CI failed on a docstring of
`GeneralizedPower/PlaneWaveBoundaryValue.lean` quoting [DSS92, III.4.3, p. 341], "admit distributional
boundary values".  Comments (`--` and nested `/- ... -/`, docstrings included) and string
literals are blanked first, keeping line numbers, and only what is left is searched.

Prints `path:line: text` for each hit and exits 1 if there is any.  Usage:
    python3 scripts/find_sorry.py [DIR ...]      (default: CliffordAnalysis ClassicalAnalysis)
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

WORD = re.compile(r"(?<![\w.'])(sorry|sorryAx|admit)(?![\w'])")


def code_only(src: str) -> str:
    """`src` with comments and string literals replaced by spaces, newlines kept."""
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        c, nxt = src[i], src[i + 1] if i + 1 < n else ""
        if depth:
            if c == "/" and nxt == "-":
                depth, i = depth + 1, i + 2
                out.append("  ")
            elif c == "-" and nxt == "/":
                depth, i = depth - 1, i + 2
                out.append("  ")
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif c == "/" and nxt == "-":
            depth, i = 1, i + 2
            out.append("  ")
        elif c == "-" and nxt == "-":
            j = src.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        elif c == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append("".join("\n" if ch == "\n" else " " for ch in src[i:j + 1]))
            i = j + 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def main(dirs: list[str]) -> int:
    hits = 0
    for d in dirs:
        for path in sorted(Path(d).rglob("*.lean")):
            src = path.read_text(encoding="utf-8")
            lines = src.split("\n")
            for k, line in enumerate(code_only(src).split("\n")):
                if WORD.search(line):
                    print(f"{path}:{k + 1}: {lines[k].strip()}")
                    hits += 1
    return 1 if hits else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:] or ["CliffordAnalysis", "ClassicalAnalysis"]))
