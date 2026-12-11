#!/usr/bin/env python3
"""Run `lake comparator` over `comparator.json` in batches, with a memory watchdog.

    python3 -B scripts/comparator_batched.py                      # every name, batches of 500
    python3 -B scripts/comparator_batched.py --start 0 --end 200  # names 0..199 only
    python3 -B scripts/comparator_batched.py --batch-size 100 --min-available-gb 6
    python3 -B scripts/comparator_batched.py --exclude NAME ...   # leave NAME unjudged, say so

Run from the repository root after `lake build`.  Options:

    --batch-size N        names per `lake comparator` run (default 500)
    --start I, --end J    judge the names with index I <= k < J of `theorem_names` (default all)
    --min-available-gb G  watchdog: kill the run when MemAvailable falls below G GB and record the
                          batch as OOM-KILLED (default 6; 0 disables the watchdog)
    --exclude NAME        do not judge NAME (repeatable); the summary lists it as excluded
    --config FILE         the full configuration (default comparator.json)
    --out-dir DIR         batch configurations, logs and the summary (default
                          .lake/comparator-batched)
    --no-sandbox          pass `--inadvisably-no-sandbox` (macOS, where `bwrap` does not exist)

Why batches.  `lake comparator` exports every name it judges from the challenge and the solution
and replays the solution's export through `leanchecker`.  All 8,937 names in one run fail twice:
  * The exporter runs inside `bwrap`, and its command line carries one argument per name, after
    about 90 fixed ones: the sandbox's mounts and environment, the module, and the 33 kernel
    primitives, permitted axioms and `Quot` constants `lake` always exports.  bubblewrap refuses
    more than 9,000 arguments ("Exceeded maximum number of arguments"), so a run may name at most
    about 8,900 theorems.  This stopped the hosted CI run at `0cd6d101` (2026-12-04).
  * Memory.  On a 62 GB machine a batch of 1,500 names exhausted the memory and took the whole
    machine down (2026-12-04).  The cause was one declaration, not the batch size: the closing
    `rfl` of `hardyDegreeAbel_rapidGraph` (`Hardy/SzegoDiagonals/Abel/EulerianGraphScale.lean`),
    in the closure of `BDeS08.proposition_6_3_positive_real_printed`, took `leanchecker` past 45 GB
    alone; proved by rewriting since 0.5.0, it replays in 52 s and 0.8 GB.  Since then a batch peaks at 6.0 GB for 100 names and 6.5 GB for 1,000 (2026-12-07,
    summed over the run's processes), most of it the exporter loading the library.  The watchdog
    stays, so that a declaration like that one costs one batch and not the machine.
Each batch is judged by its own `lake comparator --config <batch file>`, so `comparator.json` itself
is never rewritten.  The script still compares it with its starting contents on every exit path,
interrupts included, and restores it if anything changed it.

The watchdog (Linux only: it reads /proc).  Each run starts in its own process group.  Once a
second the script reads MemAvailable; below the threshold it kills every process descended from
the run (`bwrap` starts the sandboxed process in a new session, so the process group alone does
not reach it) and records the batch as OOM-KILLED instead of letting the kernel's OOM killer, or a
full machine, decide.  It also records each batch's peak resident memory, summed over the run's
processes.  It kills only its own run's processes, never every `leanchecker` on the machine.

The sandbox's PATH.  `lake`'s sandbox mounts a tmpfs over `/run`, so on NixOS, where `git`, `env`
and the shell utilities are links under `/run/current-system`, nothing on PATH resolves inside it.
The script resolves `dirname`, `git`, `env`, `bash`, `sed`, `grep` and `find` to their real files and
puts those directories first on PATH, and points COMPARATOR_BWRAP at the real `bwrap` (from PATH,
else `/nix/store/*-bubblewrap-*/bin/bwrap`) unless it is set already.  On an ordinary Linux system
(the GitHub runner) the same resolution gives `/usr/bin` and changes nothing.

Output.  `<out-dir>/batch-<start>.log` holds each run's output and `<out-dir>/summary.txt` the
summary: per batch its range, verdict, time and peak memory, then every name not accepted (failed or
OOM-killed), the count not reached after an interrupt, the excluded names and the total time.  A batch is accepted only if `lake comparator` exits 0
and prints "Your solution is okay!".  The script exits 0 only if every batch was accepted; 1 if any
failed or was killed; 2 on a usage error; 130 if interrupted.
"""
from __future__ import annotations

import argparse
import glob
import json
import os
import shutil
import signal
import subprocess
import sys
import time

TOOLS = ["dirname", "git", "env", "bash", "sed", "grep", "find"]
OK_LINE = "Your solution is okay!"


class Interrupted(Exception):
    pass


def on_signal(signum, _frame):
    raise Interrupted(signal.Signals(signum).name)


def mem_available_kb() -> int:
    """MemAvailable in kB; unbounded where there is no /proc/meminfo (macOS: no watchdog)."""
    try:
        with open("/proc/meminfo") as f:
            for line in f:
                if line.startswith("MemAvailable:"):
                    return int(line.split()[1])
    except OSError:
        pass
    return 1 << 62


def descendants(root: int) -> list[int]:
    """Every live process below `root`, read off /proc (Linux); empty elsewhere."""
    children: dict[int, list[int]] = {}
    for entry in os.listdir("/proc") if os.path.isdir("/proc") else []:
        if not entry.isdigit():
            continue
        try:
            with open(f"/proc/{entry}/stat") as f:
                stat = f.read()
        except OSError:
            continue
        ppid = int(stat[stat.rindex(")") + 2:].split()[1])
        children.setdefault(ppid, []).append(int(entry))
    out, stack = [], [root]
    while stack:
        for c in children.get(stack.pop(), []):
            out.append(c)
            stack.append(c)
    return out


def rss_kb(pids: list[int]) -> int:
    total = 0
    for pid in pids:
        try:
            with open(f"/proc/{pid}/statm") as f:
                total += int(f.read().split()[1]) * (os.sysconf("SC_PAGE_SIZE") // 1024)
        except OSError:
            pass
    return total


def kill_tree(proc: subprocess.Popen) -> None:
    for pid in [proc.pid] + descendants(proc.pid):
        try:
            os.kill(pid, signal.SIGKILL)
        except OSError:
            pass
    try:
        os.killpg(proc.pid, signal.SIGKILL)
    except OSError:
        pass
    proc.wait()


def sandbox_env(no_sandbox: bool) -> tuple[dict[str, str], list[str]]:
    """The environment for `lake comparator`, and notes on what was changed."""
    env, notes = dict(os.environ), []
    if no_sandbox or not sys.platform.startswith("linux"):
        return env, notes
    dirs: list[str] = []
    for tool in TOOLS:
        path = shutil.which(tool)
        if path:
            d = os.path.dirname(os.path.realpath(path))
            if d not in dirs:
                dirs.append(d)
    if "COMPARATOR_BWRAP" not in env:
        bwrap = shutil.which("bwrap")
        bwrap = os.path.realpath(bwrap) if bwrap else None
        if bwrap is None or bwrap.startswith("/run/"):
            found = sorted(glob.glob("/nix/store/*-bubblewrap-*/bin/bwrap"))
            bwrap = found[-1] if found else bwrap
        if bwrap:
            env["COMPARATOR_BWRAP"] = bwrap
            notes.append(f"COMPARATOR_BWRAP={bwrap}")
    if dirs:
        env["PATH"] = os.pathsep.join(dirs + [env.get("PATH", "")])
        notes.append("PATH prefixed with " + os.pathsep.join(dirs))
    return env, notes


def run_batch(cmd: list[str], env: dict[str, str], log_path: str,
              min_kb: int) -> tuple[str, float, int]:
    """Runs one `lake comparator`; returns the verdict, seconds and peak RSS in kB."""
    t0, peak, killed = time.monotonic(), 0, False
    with open(log_path, "w") as log:
        proc = subprocess.Popen(cmd, env=env, stdout=log, stderr=subprocess.STDOUT,
                                stdin=subprocess.DEVNULL, start_new_session=True)
        try:
            while proc.poll() is None:
                peak = max(peak, rss_kb([proc.pid] + descendants(proc.pid)))
                if min_kb and mem_available_kb() < min_kb:
                    killed = True
                    kill_tree(proc)
                    break
                time.sleep(1)
        except BaseException:
            kill_tree(proc)
            raise
    seconds = time.monotonic() - t0
    if killed:
        with open(log_path, "a") as log:
            log.write(f"\ncomparator_batched.py: OOM-KILLED, MemAvailable below "
                      f"{min_kb // 1048576} GB\n")
        return "OOM-KILLED", seconds, peak
    with open(log_path) as log:
        ok = proc.returncode == 0 and OK_LINE in log.read()
    return ("accepted" if ok else "FAILED"), seconds, peak


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--batch-size", type=int, default=500)
    ap.add_argument("--start", type=int, default=0)
    ap.add_argument("--end", type=int, default=None)
    ap.add_argument("--min-available-gb", type=float, default=6.0)
    ap.add_argument("--exclude", action="append", default=[])
    ap.add_argument("--config", default="comparator.json")
    ap.add_argument("--out-dir", default=os.path.join(".lake", "comparator-batched"))
    ap.add_argument("--no-sandbox", action="store_true")
    args = ap.parse_args()
    if args.batch_size < 1:
        ap.error("--batch-size must be positive")

    with open(args.config, "rb") as f:
        original = f.read()
    cfg = json.loads(original)
    names: list[str] = cfg["theorem_names"]
    end = len(names) if args.end is None else min(args.end, len(names))
    if not 0 <= args.start <= end:
        ap.error(f"empty or invalid range {args.start}..{end} of {len(names)} names")
    unknown = [n for n in args.exclude if n not in names]
    if unknown:
        ap.error("--exclude names not in the configuration: " + ", ".join(unknown))

    selected = [(i, n) for i, n in enumerate(names[args.start:end], args.start)
                if n not in args.exclude]
    excluded = [n for n in names[args.start:end] if n in args.exclude]
    if not selected:
        ap.error(f"no name to judge in {args.start}..{end - 1}")
    os.makedirs(args.out_dir, exist_ok=True)
    env, notes = sandbox_env(args.no_sandbox)
    min_kb = int(args.min_available_gb * 1048576)
    lake = ["lake", "comparator"] + (["--inadvisably-no-sandbox"] if args.no_sandbox else [])

    for sig in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
        signal.signal(sig, on_signal)

    rows, not_accepted, accepted, status = [], [], 0, 0
    t0 = time.monotonic()
    print(f"comparator_batched: names {args.start}..{end - 1} of {len(names)}, "
          f"{len(selected)} to judge, batches of {args.batch_size}", flush=True)
    for note in notes:
        print(f"comparator_batched: {note}", flush=True)
    try:
        for b in range(0, len(selected), args.batch_size):
            batch = selected[b:b + args.batch_size]
            first, last = batch[0][0], batch[-1][0]
            batch_cfg = dict(cfg, theorem_names=[n for _, n in batch])
            cfg_path = os.path.abspath(os.path.join(args.out_dir, f"batch-{first}.json"))
            with open(cfg_path, "w") as f:
                json.dump(batch_cfg, f, indent=2)
            log_path = os.path.join(args.out_dir, f"batch-{first}.log")
            verdict, secs, peak = run_batch(lake + ["--config", cfg_path], env, log_path, min_kb)
            row = (f"names {first}..{last} ({len(batch)}): {verdict}, {secs:.0f} s, "
                   f"peak {peak / 1048576:.1f} GB, log {log_path}")
            print("comparator_batched: " + row, flush=True)
            rows.append(row)
            if verdict == "accepted":
                accepted += len(batch)
            else:
                status = 1
                not_accepted += [f"{verdict} {n}" for _, n in batch]
    except Interrupted as e:
        rows.append(f"INTERRUPTED by {e}")
        status = 130
    except KeyboardInterrupt:
        rows.append("INTERRUPTED by SIGINT")
        status = 130
    finally:
        with open(args.config, "rb") as f:
            changed = f.read() != original
        if changed:
            with open(args.config, "wb") as f:
                f.write(original)
            rows.append(f"{args.config} had changed during the run and was restored")
        total = time.monotonic() - t0
        tail = [
            f"accepted: {accepted} of {len(selected)} judged",
            f"not accepted: {len(not_accepted)}", *("  " + n for n in not_accepted),
            f"not reached (interrupted): {len(selected) - accepted - len(not_accepted)}",
            f"excluded (not judged): {len(excluded)}", *("  " + n for n in excluded),
            f"time: {total:.0f} s",
        ]
        head = [
            f"lake comparator in batches of {args.batch_size}, names {args.start}..{end - 1} "
            f"of {len(names)} in {args.config}",
            f"watchdog: MemAvailable below {args.min_available_gb:g} GB"
            if min_kb else "watchdog: off",
        ]
        with open(os.path.join(args.out_dir, "summary.txt"), "w") as f:
            f.write("\n".join(head + notes + [""] + rows + [""] + tail) + "\n")
        print("\n".join(tail), flush=True)
    if status == 0 and accepted != len(selected):
        status = 1
    return status


if __name__ == "__main__":
    sys.exit(main())
