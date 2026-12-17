"""Check and package the Medium extension from a clean source archive.

Workspace command in PowerShell, from Medium75:
  . ./local.ps1
  python -I build_medium.py

Use --warm for early checks only. Use --fresh to ignore the extension cache.
The released archive uses ordinary Lake, independently of this local script.
"""
import argparse
import concurrent.futures as cf
import graphlib
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile

HERE = Path(__file__).resolve().parent
PAPER = HERE.parent / "Paper75"
OLD = PAPER / "tmp/large/extracted/anc/lean"
LIB = Path(".lake/build/lib/lean")
CACHE = HERE / ".verify"
OUT = HERE / "output"
ROOT = "UNTwentyTwo"
FLOW = HERE.parent / "Flow75"
FLOW_ZIP = "cb285858fc2bcfb9904d0b7a7d1b8b7cdc8fd9a218a2a5a12acc48ae7b7968a7"
FLOW_LOG = "d34ea767ef53b1efcf4a5583911f5dd907625a3f41320f501318e96f668a7e06"
OLD_ZIP = "6407cda03c64e3d3b6fb0a6c503248487952a07de7028ffd3b0d8ee730a43306"
OLD_OBJECTS = "64ad04b7a200d2f420151c480b8269da1b0f17e7f2e0d0b1904be1ac4c812b60"
LOCAL = re.compile(r"(?:[LU]N|MC)[A-Za-z0-9_]+")
PREVIOUS = re.compile(r"[LU]M[A-Za-z0-9_]+")
IMPORT = re.compile(r"^import ([A-Za-z0-9_.]+)[ \t]*$", re.M)
BANNED = re.compile(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide)\b")
AUDIT = """import Quartic75

#check Mid75.twenty_two
#print axioms Mid75.twenty_two

example : (22 : ℕ∞) ≤ (Quartic75.Dynamics.hyperbolicCycles Quartic75.field).encard :=
  Mid75.twenty_two
"""
README = """The new Lean extension proves at least 22 distinct hyperbolic limit cycles
of the fixed rational quartic without further hypotheses. This count includes
the 14 in the earlier Lean extension. The formal count of 75 still requires
additional hypotheses. See lean/MEDIUM.txt for details and instructions.

Description of the preceding extension
--------------------------------------
"""


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def source(name):
    return "lean/Quartic75/Medium/" + name + ".lean"


def collect(files, warm, targets=()):
    graph = {}

    def visit(name):
        if name in graph:
            return
        body = (HERE / (name + ".lean")).read_text(encoding="utf8")
        imports = IMPORT.findall(body)
        require(imports and len(imports) == len(re.findall(r"^\s*(?:public\s+)?import\b", body, re.M)),
                "Check import syntax in " + name)
        require(not BANNED.search(body), "Unreviewed syntax in " + name)
        graph[name] = []
        for mod in imports:
            if LOCAL.fullmatch(mod):
                graph[name].append(mod)
                visit(mod)
            elif PREVIOUS.fullmatch(mod):
                require("lean/Quartic75/Flow/" + mod + ".lean" in files, "Missing " + mod)
            else:
                require(mod.startswith("Mathlib.") or
                        "lean/" + mod.replace(".", "/") + ".lean" in files,
                        "Unknown dependency " + mod)
        def rewrite(m):
            if LOCAL.fullmatch(m[1]):
                return "import Quartic75.Medium." + m[1]
            if PREVIOUS.fullmatch(m[1]):
                return "import Quartic75.Flow." + m[1]
            return m[0]

        rewritten = IMPORT.sub(rewrite, body)
        files[source(name)] = rewritten.encode("utf8")

    if targets:
        require(warm and all(LOCAL.fullmatch(k) for k in targets),
                "Use --warm and valid local module names with --target")
        for name in targets:
            visit(name)
    elif warm:
        # A development .olean's timestamp is only a hint that its
        # source is ready. No development .olean is ever imported.
        for path in sorted(HERE.glob("*.lean")):
            obj = path.with_suffix(".olean")
            if LOCAL.fullmatch(path.stem) and obj.is_file() and obj.stat().st_mtime >= path.stat().st_mtime:
                visit(path.stem)
    else:
        visit(ROOT)
        files["lean/Quartic75.lean"] += ("import Quartic75.Medium." + ROOT + "\n").encode()
        files["lean/MEDIUM.txt"] = (HERE / "MEDIUM.txt").read_bytes()
        files["lean/AuditMedium.lean"] = AUDIT.encode()
        files["README.txt"] = README.encode() + files["README.txt"]
    return graph


def baseline():
    archive = (PAPER / "output/quartic75-lean.zip").read_bytes()
    require(digest(archive) == OLD_ZIP, "Base distribution changed")
    with zipfile.ZipFile(io.BytesIO(archive)) as z:
        files = {name: z.read(name) for name in z.namelist()}
    checked = dict(re.findall(r"^OK (\S+\.lean) ([0-9a-f]{64})$",
                   (PAPER / "tmp/large/lean-results.txt").read_text("utf8"), re.M))
    objects = {}
    for name, raw in files.items():
        if not name.endswith(".lean"):
            continue
        rel = name.removeprefix("lean/")
        require(digest(raw) == checked[rel] and raw == (OLD / rel).read_bytes(), rel)
        if rel != "Audit.lean":
            p = Path(rel).with_suffix(".olean")
            objects[p.as_posix()] = (OLD / LIB / p).read_bytes()
    manifest = "".join(digest(objects[k]) + "  " + k + "\n" for k in sorted(objects))
    require(digest(manifest.encode()) == OLD_OBJECTS, "Base .olean digests changed")
    # Require the exact prior source archive and independently pinned build log.
    archive = (FLOW / "output/quartic75-flow.zip").read_bytes()
    log = (FLOW / "output/validation.txt").read_bytes()
    require(digest(archive) == FLOW_ZIP and digest(log) == FLOW_LOG, "Flow75 release changed")
    with zipfile.ZipFile(io.BytesIO(archive)) as z:
        allfiles = {name: z.read(name) for name in z.namelist()}
    for name, raw in files.items():
        if name == "lean/Quartic75.lean":
            raw += b"import Quartic75.Flow.UMFourteen\n"
        require(raw == allfiles[name], "Changed base file " + name)
    flow = re.findall(r"^(?:REUSE|BUILD) ([0-9a-f]{64}) ([0-9a-f]{64}) ([LU]M\w+)$",
                      log.decode(), re.M)
    require(len(flow) == 76, "Wrong number of Flow75 modules")
    index = {digest(p.read_bytes()): p for p in (FLOW / ".verify").glob("*.olean")}
    for src, sha, name in flow:
        module = "Quartic75/Flow/" + name
        require(digest(allfiles["lean/" + module + ".lean"]) == src, module)
        data = index[sha].read_bytes()
        require(digest(data) == sha, "Object changed for " + name)
        objects[module + ".olean"] = data
    return allfiles, objects


def environment(manifest, build):
    lean = shutil.which("lean")
    version = subprocess.check_output([lean, "--version"], encoding="utf8").strip()
    require("version 4.30.0," in version, "Wrong Lean version")
    dirs = [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep)]
    require(dirs[:3] == [HERE, FLOW, OLD / LIB], "Source ./local.ps1 before running the script")
    packages = json.loads(manifest)["packages"]
    require(len(dirs) == 3 + len(packages), "Unexpected Lean search paths")
    for path, spec in zip(dirs[3:], packages):
        root = path.parents[3]
        require(root.name == spec["name"] and path == root / LIB, "Unexpected " + str(path))
        got = (root / ".git/HEAD").read_text().strip()
        if got.startswith("ref:"):
            got = subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True).strip()
        require(got == spec["rev"], "Wrong checkout of " + root.name)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(map(str, [build, *dirs[3:]]))
    env["LEAN_NUM_THREADS"] = "2"
    return lean, env, version


def run(args, project, env):
    proc = subprocess.run(args, cwd=project, env=env, capture_output=True, encoding="utf8")
    log = proc.stdout + proc.stderr
    if proc.returncode:
        raise RuntimeError(f"{args[-1]} returned {proc.returncode}\n{log}")
    return log


def compile_medium(project, files, graph, objects, opt):
    build = project / LIB
    (build / "Quartic75/Medium").mkdir(parents=True)
    lean, env, version = environment(files["lean/lake-manifest.json"], build)
    args = [lean, "-DwarningAsError=true"]
    for name, raw in objects.items():
        if name != "Quartic75.olean":
            (build / name).parent.mkdir(parents=True, exist_ok=True)
            (build / name).write_bytes(raw)
    stamp = (version, digest(Path(lean).read_bytes()), OLD_ZIP, OLD_OBJECTS, FLOW_ZIP, FLOW_LOG, args[1])
    verified = {}

    def check(name):
        rel = Path(source(name)).relative_to("lean")
        sha = digest((project / rel).read_bytes())
        key = digest(json.dumps((stamp, name, sha, [verified[k][:2] for k in graph[name]])).encode())
        obj = build / rel.with_suffix(".olean")
        cache = CACHE / (key + ".olean")
        expected = cache.with_suffix(".sha256")
        if not opt.fresh and cache.exists() and expected.exists():
            data = cache.read_bytes()
            require(digest(data) == expected.read_text().strip(), "Corrupt cache for " + name)
            obj.write_bytes(data)
            mode = "REUSE"
        else:
            run(args + ["-o", str(obj), rel.as_posix()], project, env)
            data = obj.read_bytes()
            require(bool(data), "Missing object for " + name)
            cache.write_bytes(data)
            expected.write_text(digest(data))
            mode = "BUILD"
        print(mode, name, flush=True)
        return key, digest(data), sha, mode

    order = list(graphlib.TopologicalSorter(graph).static_order())
    rank = dict.fromkeys(order, 0)
    for name in reversed(order):
        for dep in graph[name]:
            rank[dep] = max(rank[dep], 1 + rank[name])
    sorter = graphlib.TopologicalSorter(graph)
    sorter.prepare()
    ready, pending = [], {}
    with cf.ThreadPoolExecutor(max_workers=opt.jobs) as pool:
        while sorter.is_active():
            ready.extend(sorter.get_ready())
            ready.sort(key=lambda k: (rank[k], k))
            while ready and len(pending) < opt.jobs:
                name = ready.pop()
                pending[pool.submit(check, name)] = name
            done, _ = cf.wait(pending, return_when=cf.FIRST_COMPLETED)
            for job in done:
                name = pending.pop(job)
                verified[name] = job.result()
                sorter.done(name)
    report = [version, "Base archive SHA256 " + OLD_ZIP, "Base object manifest SHA256 " + OLD_OBJECTS,
              "Flow75 archive SHA256 " + FLOW_ZIP, "Flow75 validation report SHA256 " + FLOW_LOG,
              f"{len(objects)-1} base modules reused after source and object checks.",
              "REUSE indicates an earlier build by this script using the same source and dependencies.",
              "Medium module source and object SHA256 digests"]
    for name in sorted(verified):
        _, obj, src, mode = verified[name]
        report.append(f"{mode} {src} {obj} {name}")
    if not opt.warm:
        inputs = run([sys.executable, "-I", "-B", "tools/field_data.py", "../coefficients.json"],
                     project, env)
        require("Checked every digit of the 24 fixed rational inputs." in inputs,
                "Digit comparison failed")
        report.append(inputs.strip())
        run(args + ["-o", str(build / "Quartic75.olean"), "Quartic75.lean"], project, env)
        log = run(args + ["AuditMedium.lean"], project, env)
        axioms = re.findall(r"'Mid75.twenty_two' depends on axioms:\s*\[([^]]*)\]", log)
        require(len(axioms) == 1 and set(axioms[0].split(", ")) <=
                {"propext", "Classical.choice", "Quot.sound"}, "Axiom audit failed\n" + log)
        print(log, flush=True)
        report.extend([f"Checked {len(verified)} Medium modules and rebuilt the umbrella with warnings as errors.",
                       "The exact type was checked by lean/AuditMedium.lean.", log.strip()])
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--warm", action="store_true", help="check ready modules without releasing")
    parser.add_argument("--target", action="append", default=[],
                        help="check this ready module and its imports only (repeatable, with --warm)")
    parser.add_argument("--fresh", action="store_true", help="ignore stored extension builds")
    parser.add_argument("--jobs", type=int, default=2, choices=[1, 2])
    opt = parser.parse_args()
    sys.stdout.reconfigure(encoding="utf8")
    files, objects = baseline()
    original = files.copy()
    graph = collect(files, opt.warm, opt.target)
    print("Checking", len(graph), "Medium modules.", flush=True)
    CACHE.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=CACHE, prefix="src") as tmp:
        stage = Path(tmp)
        archive = stage / "quartic75-medium.zip"
        with zipfile.ZipFile(archive, "w") as z:
            for name, raw in sorted(files.items()):
                z.writestr(zipfile.ZipInfo(name), raw, compress_type=zipfile.ZIP_DEFLATED)
        with zipfile.ZipFile(archive) as z:
            z.extractall(stage)
        for name, raw in files.items():
            require((stage / name).read_bytes() == raw, "Extraction mismatch " + name)
        report = compile_medium(stage / "lean", files, graph, objects, opt)
        if opt.warm:
            print("Early check only. No release produced.")
            return
        collect(original, False)
        require(files == original, "Sources changed during validation. Run again.")
        sha = digest(archive.read_bytes())
        report.append(sha + "  " + archive.name)
        output = stage / "validation.txt"
        output.write_bytes(("\n".join(report) + "\n").encode())
        OUT.mkdir(exist_ok=True)
        archive.replace(OUT / archive.name)
        output.replace(OUT / output.name)
        print(report[-1])


if __name__ == "__main__":
    main()
