"""Recheck the source distribution with a bounded number of Lean processes.

Run in lean/ with Python 3.10 or newer and the pinned dependencies ready.

    lake env python -I -B tools/check_full.py --jobs 1

Only new project objects are used. The Lean installation and the external
dependencies from Lake's environment are trusted. Temporary objects are
removed on exit. No project source or existing object is overwritten.
"""
import argparse
import concurrent.futures as cf
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


def graph(root):
    files = [root / "Quartic75.lean", *(root / "Quartic75").rglob("*.lean")]
    out = {}
    for file in files:
        body = file.read_text("utf8")
        imports = re.findall(r"^import (Quartic75(?:\.\w+)*)\s*$", body, re.M)
        out[file.relative_to(root)] = [Path(k.replace(".", "/") + ".lean") for k in imports]
    for names in out.values():
        if set(names) - out.keys():
            raise ValueError("Missing project sources " + repr(set(names) - out.keys()))
    return out


def environment(root, dest):
    deps = []
    for p in os.environ.get("LEAN_PATH", "").split(os.pathsep):
        where = (root / p).resolve()
        if where in (root, root / ".lake/build/lib/lean"):
            continue
        if (where / "Quartic75.olean").exists() or (where / "Quartic75").is_dir():
            raise ValueError("Another Quartic75 on the import path " + str(where))
        deps.append(str(where))
    return dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join([str(dest), *deps]))


def run(root, env, argv):
    p = subprocess.run(argv, cwd=root, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, encoding="utf8", errors="replace")
    if p.returncode:
        raise RuntimeError(f"{argv[-1]} exited with status {p.returncode}\n{p.stdout}")
    return p.stdout


def build(root, dest, jobs):
    env = environment(root, dest)
    args = ["lean", "-s65536", "-j1", "-DwarningAsError=true"]
    sources = graph(root)
    sorter = TopologicalSorter(sources)
    sorter.prepare()

    def check(src):
        obj = (dest / src).with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        run(root, env, args + ["-o", str(obj), src.as_posix()])
        if not obj.is_file() or obj.stat().st_size == 0:
            raise RuntimeError("No new object for " + str(src))

    ready, active, count = [], {}, 0
    with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
        while sorter.is_active():
            ready.extend(sorter.get_ready())
            while ready and len(active) < jobs:
                src = ready.pop()
                active[pool.submit(check, src)] = src
            finished, _ = cf.wait(active, return_when=cf.FIRST_COMPLETED)
            for job in finished:
                job.result()
                src = active.pop(job)
                sorter.done(src)
                count += 1
                print(f"{count}/{len(sources)} {src}", flush=True)
    return run(root, env, args + ["AuditFull.lean"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, choices=range(1, 5), default=1)
    opt = parser.parse_args()
    sys.stdout.reconfigure(encoding="utf8")
    root = Path.cwd().resolve()
    if not all((root / s).is_file() for s in ("AuditFull.lean", "lean-toolchain", "Quartic75.lean")):
        raise ValueError("Run this check in lean/ of the Full distribution")
    version = run(root, os.environ, ["lean", "--version"])
    if "version 4.30.0," not in version:
        raise ValueError("Expected Lean 4.30.0")
    print(version, end="")
    print(run(root, os.environ,
              [sys.executable, "-I", "-B", "tools/field_data.py", "../coefficients.json"]), end="")
    with tempfile.TemporaryDirectory(prefix="quartic75-") as directory:
        log = build(root, Path(directory).resolve(), opt.jobs)
    print(log, end="")
    expected = {"Full75.seventy_five", "Full75.seventy_five_images",
                "Full75.seventy_five_disjoint", "Full75.seventy_five_cycles",
                "Quartic75.degrees", "Quartic75.field_projective"}
    rows = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", log)
    if len(rows) != len(expected) or {k for k, _ in rows} != expected:
        raise ValueError("Incomplete axiom report")
    for name, axioms in rows:
        if set(map(str.strip, axioms.split(","))) - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError("Unexpected axiom of " + name)
    print("The explicit degree and 75-cycle audit passed.")


if __name__ == "__main__":
    main()
