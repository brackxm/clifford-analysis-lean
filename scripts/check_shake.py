#!/usr/bin/env python3
"""The import gate: no import that `lake shake` would remove.

    python3 -B scripts/check_shake.py            # runs `lake shake` on the two libraries
    python3 -B scripts/check_shake.py LOG        # reads a saved `lake shake --gh-style` output

`lake shake --keep-public --gh-style CliffordAnalysis ClassicalAnalysis` reports two kinds of
finding, each under the file it concerns:

    <file>:<line>:<col>: warning: unused import (use `lake shake --fix` ...)
      remove #[public import Mathlib.X]
    <file>:<line>:<col>: warning: add #[import Mathlib.Tactic.TypeStar] instead
      add #[import Mathlib.Tactic.TypeStar]

Only the first kind fails the gate.  Since Lean v4.36.0, shake also asks every file to import
directly, as a private import, each module whose compile-time syntax it uses (`Type*` from
`Mathlib.Tactic.TypeStar`, the style linter, `Aesop.Main`): about 790 such requests on this
library, none of which changes what is imported transitively.  mathlib does not follow them
(its own CI does not run shake), so the gate ignores the `add` requests and fails on any
`remove`.  The script also fails if shake exits nonzero without a finding it recognises, so
that a crash or a change of output format cannot pass.
"""
from __future__ import annotations

import re
import subprocess
import sys

REMOVE = re.compile(r"^\s*remove #\[")
UNUSED = re.compile(r": warning: unused import\b")
ADD = re.compile(r"^\s*add #\[|: warning: add #\[")
HEADER = re.compile(r"^\S.*\.lean:$")


def main() -> int:
    if len(sys.argv) > 1:
        with open(sys.argv[1], encoding="utf-8") as f:
            out, rc = f.read(), None
    else:
        p = subprocess.run(
            ["lake", "shake", "--keep-public", "--gh-style", "CliffordAnalysis", "ClassicalAnalysis"],
            capture_output=True, text=True,
        )
        out, rc = p.stdout + p.stderr, p.returncode
    lines = out.splitlines()
    removals, adds, unknown, current = [], 0, [], None
    for line in lines:
        if not line.strip():
            continue
        if HEADER.match(line):
            current = line[:-1]
        elif REMOVE.match(line) or UNUSED.search(line):
            if REMOVE.match(line):
                removals.append(f"{current}: {line.strip()}")
        elif ADD.search(line):
            adds += 1
        else:
            unknown.append(line)
    for r in removals:
        print(r)
    for u in unknown:
        print(f"unrecognised shake output: {u}")
    print(f"lake shake: {len(removals)} import(s) to remove, {adds} `add` line(s) ignored")
    if removals or unknown:
        return 1
    if rc not in (None, 0) and adds == 0:
        print(f"lake shake exited {rc} with no finding recognised")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
