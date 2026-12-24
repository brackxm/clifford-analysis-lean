#!/usr/bin/env bash
# Run mathlib's environment linter (`lake exe runLinter`) on every module of the library.
#
# `lake exe runLinter M` lints every declaration of `M`'s import closure whose module name starts
# with `M`'s root (`getDeclsInPackage M.getRoot`): `runLinter CliffordAnalysis` lints the whole
# `CliffordAnalysis` library in one process (checked 2026-12-08) and none of `ClassicalAnalysis`.
# The modules are named one by one instead; they are every `.lean` file under `CliffordAnalysis/`
# and `ClassicalAnalysis/`.
#
# They are linted in chunks: one run over all of them died silently partway through (exit 1, no
# finding reported, 2026-09-29).  A chunk passes only if it exits 0 *and* reports
# "Linting passed" for every module in it, so a run that stops early cannot pass.  The chunks run
# one after another (47 minutes on a laptop): each `runLinter` loads mathlib and the library, several
# GB, and four at once exhausted a 24 GB machine (2026-09-30).  By 2026-10-05 the library had doubled:
# five modules already peaked at 12 GB, and every chunk of 25 died silently (exit 1, empty log) on that
# machine; chunks of 8 pass, 46 of them in about 45 minutes.
#
# On a machine with the memory for it, `LINT_JOBS=n` runs n chunks at a time (default 1).  By
# 2026-11-03 the heaviest chunks (`FunctionTheory/`) need over 25 GB: on a 62 GB machine four jobs
# exhausted the memory and three chunks died, while two passed in 49 minutes, about half the
# serial time, peaking at 56 GB.
#
# Run from the repository root after `lake build`.
set -euo pipefail

CHUNK=8
JOBS="${LINT_JOBS:-1}"

# One chunk: the module names are in the file "$2".
if [ "${1:-}" = "--chunk" ]; then
  modules=()
  while IFS= read -r m; do modules+=("$m"); done < "$2"
  log="$2.log"
  if ! lake exe runLinter "${modules[@]}" >"$log" 2>&1; then
    cat "$log"
    echo "::error::runLinter failed on ${modules[0]} ... ${modules[${#modules[@]}-1]}"
    exit 1
  fi
  status=0
  for m in "${modules[@]}"; do
    if ! grep -qxF -- "-- Linting passed for $m." "$log"; then
      cat "$log"
      echo "::error::runLinter did not report a pass for $m"
      status=1
    fi
  done
  exit "$status"
fi

# A read loop, not `mapfile`: the self-hosted runner's /bin/bash is 3.2, which lacks it.
modules=()
while IFS= read -r m; do modules+=("$m"); done \
  < <(find CliffordAnalysis ClassicalAnalysis -name '*.lean' | sed 's/\.lean$//; s#/#.#g' | sort)
if [ "${#modules[@]}" -eq 0 ]; then
  echo "::error::no modules found under CliffordAnalysis/ or ClassicalAnalysis/; the lint would pass vacuously"
  exit 1
fi

dir="$(mktemp -d)"
trap 'rm -rf "$dir"' EXIT
printf '%s\n' "${modules[@]}" | split -l "$CHUNK" - "$dir/chunk_"
echo "linting ${#modules[@]} modules in chunks of $CHUNK, $JOBS chunk(s) at a time"

status=0
# xargs exits non-zero if any chunk fails; every chunk still runs.
printf '%s\n' "$dir"/chunk_* | xargs -P "$JOBS" -n 1 bash "$0" --chunk || status=1
if [ "$status" -eq 0 ]; then
  echo "all ${#modules[@]} modules pass the linter"
else
  echo "::error::the environment linter failed"
fi
exit "$status"
