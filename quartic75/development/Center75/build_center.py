"""Audit the Center extension in a separate source-only staging tree.

In Center75, source ./local.ps1 then run python -I -B build_center.py.
Earlier archive and object hashes are pinned below. Only .olean objects
are compiled, never C or native programs. Development objects only
provide readiness timestamps for --warm. The installed Lean, cached
mathlib dependencies at the pinned revisions, and this script's own
.verify cache must be trusted. Use --fresh for all Center modules.

Specify --root, --theorem, --count and --archive to publish a different
count. An accompanying THEOREM_images declaration is also audited.
Optional --also, --prefix, --guide and --audit change the additional
umbrella imports, local module prefixes and release guide or audit.
Archives with a different name get separate validation logs.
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
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
PAPER = HERE.parent / "Paper75"
OLD = PAPER / "tmp/large/extracted/anc/lean"
LIB = Path(".lake/build/lib/lean")
MEDIUM = HERE.parent / "Medium75"
MEDIUM_ZIP = "472306a2733b33de80d4b440aa65f62b803cc5bf9f6b59d84c4913f99e117096"
MEDIUM_LOG = "3b264fac98c39e610fa5dc96f6726ed6cabe593325cea79b540a99dea9fa7592"
FLOW = HERE.parent / "Flow75"
FLOW_ZIP = "cb285858fc2bcfb9904d0b7a7d1b8b7cdc8fd9a218a2a5a12acc48ae7b7968a7"
FLOW_LOG = "d34ea767ef53b1efcf4a5583911f5dd907625a3f41320f501318e96f668a7e06"
OLD_ZIP = "6407cda03c64e3d3b6fb0a6c503248487952a07de7028ffd3b0d8ee730a43306"
OLD_OBJECTS = "64ad04b7a200d2f420151c480b8269da1b0f17e7f2e0d0b1904be1ac4c812b60"
ID = r"[A-Za-z_][A-Za-z_0-9]*"
IMPORT = re.compile(r"^import ([A-Za-z0-9_.]+)[ \t]*$", re.M)
BANNED = re.compile(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|skipKernelTC|trustCompiler)\b")
AUDIT = """import Quartic75

#check {theorem}
#print axioms {theorem}
#check {theorem}_images
#print axioms {theorem}_images

example : ({count} : ℕ∞) ≤ (Quartic75.Dynamics.hyperbolicCycles Quartic75.field).encard :=
  {theorem}
"""
README = """The {title} extension proves at least {count} distinct hyperbolic limit cycles
of the fixed rational quartic without further hypotheses. The successive
lower bounds are not additive. The Lean implications for the paper's
count of 75 still require additional hypotheses. See lean/{guide}
for the proof guide. The new independent audit is lean/{audit}.

Description of the preceding extension
--------------------------------------
"""
README_FULL = """The Full extension proves at least 75 distinct hyperbolic limit cycles
of the fixed rational quartic without further hypotheses. See
lean/{guide} for the proof guide. The audit is lean/{audit}.

The successive counts in the descriptions below are lower bounds
for this same field and cannot be added together. References there
to a conditional count of 75 describe earlier stages. The original
conditional implications remain available in lean/Audit.lean.

Description of the preceding extension
--------------------------------------
"""


class Release(NamedTuple):
    layer: str
    folder: Path
    prefixes: tuple
    root: str | tuple
    modules: int
    archive_hash: str
    log_hash: str
    title: str = ""


def release_files(rel):
    label = rel.title or rel.layer
    out = (rel.folder.parent / (rel.title + "75") if rel.title else rel.folder) / "output"
    zip_name = f"quartic75-{label.lower()}.zip"
    archive = (out / zip_name).read_bytes()
    log = (out / "validation.txt").read_bytes()
    require(digest(archive) == rel.archive_hash and digest(log) == rel.log_hash,
            label + " release changed")
    require((rel.archive_hash + "  " + zip_name) in log.decode().splitlines(), "Mismatched build log")
    with zipfile.ZipFile(io.BytesIO(archive)) as z:
        return {name: z.read(name) for name in z.namelist()}, log


def root_list(rel):
    return [rel.root] if isinstance(rel.root, str) else list(rel.root)


PREVIOUS = (
    Release("Flow", FLOW, ("LM", "UM"), "UMFourteen", 76, FLOW_ZIP, FLOW_LOG),
    Release("Medium", MEDIUM, ("LN", "UN", "MC"), "UNTwentyTwo", 126, MEDIUM_ZIP, MEDIUM_LOG),
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def source(opt, name):
    return f"lean/Quartic75/{opt.layer}/{name}.lean"


def is_panel(name):
    return ("Panel" in name or "Batch" in name or name.startswith("RCRun")
            or re.match(r"^FO(?:Tab|Cache|Node|Ver)[0-9]", name) is not None)


def modules(prefixes):
    return re.compile("(?:" + "|".join(prefixes) + r")[A-Za-z0-9_]+")


def local_paths(opt, pattern):
    for folder, names in opt.source_dirs:
        for path in sorted(folder.glob(pattern + ".lean")):
            if names.fullmatch(path.stem):
                yield path


def collect(files, opt):
    graph = {}
    previous = [(modules(rel.prefixes), rel.layer) for rel in opt.previous]
    prefix = f"Quartic75.{opt.layer}."

    def visit(name):
        if name in graph:
            return
        paths = list(local_paths(opt, name))
        require(len(paths) == 1, "Missing or ambiguous local module " + name)
        body = paths[0].read_text(encoding="utf8")
        imports = IMPORT.findall(body)
        require(imports and len(imports) == len(re.findall(r"^\s*(?:public\s+)?import\b", body, re.M)),
                "Check import syntax in " + name)
        require(not BANNED.search(body), "Unreviewed syntax in " + name)
        graph[name] = []

        def rewrite(match):
            mod = match[1]
            local = mod.removeprefix(prefix)
            if opt.local.fullmatch(local):
                graph[name].append(local)
                visit(local)
                return "import " + prefix + local
            for pattern, layer in previous:
                if pattern.fullmatch(mod):
                    mod = "Quartic75." + layer + "." + mod
                    break
            require(mod == "Lean" or mod.startswith("Mathlib.") or
                    (mod != "Quartic75" and "lean/" + mod.replace(".", "/") + ".lean" in files),
                    "Unknown dependency " + mod)
            return "import " + mod

        files[source(opt, name)] = IMPORT.sub(rewrite, body).encode("utf8")

    if opt.target:
        for name in opt.target:
            visit(name)
    elif opt.warm:
        for name in opt.also:
            visit(name)
        for path in local_paths(opt, "*"):
            obj = path.with_suffix(".olean")
            if (opt.local.fullmatch(path.stem) and obj.is_file()
                    and obj.stat().st_mtime_ns >= path.stat().st_mtime_ns):
                visit(path.stem)
    else:
        for root in opt.roots:
            visit(root)
            files["lean/Quartic75.lean"] += ("import " + prefix + root + "\n").encode()
        if opt.preceding:
            prev, _ = release_files(opt.preceding)
            for name, raw in prev.items():
                if name == "lean/Quartic75.lean":
                    require(files[name].startswith(raw), "Changed earlier imports")
                elif name == "README.txt":
                    require(raw.endswith(files[name]), "Changed earlier guide")
                    files[name] = raw
                elif name not in files:
                    require(re.fullmatch(r"lean/(?:Audit[A-Za-z]+\.lean|[A-Z]+\.txt)", name),
                            "Missing earlier module " + name)
                    files[name] = raw
                else:
                    require(files[name] == raw, "Changed earlier file " + name)
        for item in (opt.guide, opt.audit):
            require("lean/" + item not in files, "Existing archive member " + item)
        files["lean/" + opt.guide] = (opt.here / opt.guide).read_bytes()
        audit = AUDIT.format(**vars(opt))
        for lemma in opt.more_lemmas:
            audit += f"\n#check {lemma}\n#print axioms {lemma}\n"
        audit += opt.audit_examples
        files["lean/" + opt.audit] = audit.encode("utf8")
        for path in opt.more_guides:
            rel = "lean/" + path.name
            require(rel not in files, "Existing archive member " + rel)
            files[rel] = path.read_bytes()
        for path in opt.more_tools:
            rel = "lean/tools/" + path.name
            require(rel not in files, "Existing archive member " + rel)
            files[rel] = path.read_bytes()
        description = README_FULL if opt.count == 75 else README
        files["README.txt"] = description.format(**vars(opt)).encode("utf8") + files["README.txt"]
    if opt.skip_panels:
        omit = set()
        for name in graphlib.TopologicalSorter(graph).static_order():
            if is_panel(name) or any(k in omit for k in graph[name]):
                omit.add(name)
        for name in omit:
            del files[source(opt, name)]
            del graph[name]
    return graph


def baseline(opt):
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
    for rel in opt.previous:
        layer, path, count = rel.layer, rel.folder, rel.modules
        allfiles, log = release_files(rel)
        for name, raw in files.items():
            if name == "lean/Quartic75.lean":
                raw += "".join(f"import Quartic75.{layer}.{root}\n"
                               for root in root_list(rel)).encode()
            if name == "README.txt":
                require(allfiles[name].endswith(raw), "Changed earlier guide")
            else:
                require(raw == allfiles[name], "Changed base file " + name)
        rows = re.findall(r"^(?:REUSE|BUILD) ([0-9a-f]{64}) ([0-9a-f]{64}) (\w+)$",
                          log.decode(), re.M)
        prefix = "Quartic75/" + layer + "/"
        represented = {"lean/" + prefix + name + ".lean" for _, _, name in rows}
        actual = {key for key in allfiles if key.startswith("lean/" + prefix) and key.endswith(".lean")}
        require(len(rows) == len(represented) == count and represented == actual,
                "Invalid module list in " + layer)
        index = {digest(p.read_bytes()): p for p in (path / ".verify").glob("*.olean")}
        for src, sha, name in rows:
            module = prefix + name
            require(digest(allfiles["lean/" + module + ".lean"]) == src, module)
            data = index[sha].read_bytes()
            require(digest(data) == sha, "Object changed for " + name)
            objects[module + ".olean"] = data
        files = allfiles
    return files, objects


def environment(manifest, build, opt):
    lean = shutil.which("lean")
    version = subprocess.check_output([lean, "--version"], encoding="utf8").strip()
    require("version 4.30.0," in version, "Wrong Lean version")
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "2"
    if opt.core_only:
        env["LEAN_PATH"] = str(build)
        return lean, env, version
    dirs = [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep)]
    local = [opt.here, *(rel.folder for rel in reversed(opt.previous)), OLD / LIB]
    require(dirs[:len(local)] == local, "Source ./local.ps1 before running the script")
    deps = dirs[len(local):]
    packages = json.loads(manifest)["packages"]
    require(len(deps) == len(packages), "Unexpected Lean search paths")
    for path, spec in zip(deps, packages):
        root = path.parents[3]
        require(root.name == spec["name"] and path == root / LIB, "Unexpected " + str(path))
        got = (root / ".git/HEAD").read_text().strip()
        if got.startswith("ref:"):
            got = subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True).strip()
        require(got == spec["rev"], "Wrong checkout of " + root.name)
    env["LEAN_PATH"] = os.pathsep.join(map(str, [build, *deps]))
    return lean, env, version


def run(args, project, env):
    proc = subprocess.run(args, cwd=project, env=env, capture_output=True, encoding="utf8")
    log = proc.stdout + proc.stderr
    if proc.returncode:
        raise RuntimeError(f"{args[-1]} returned {proc.returncode}\n{log}")
    return log


def exterior_links(files, objects, graph, opt):
    """Hash the complete imported subset of a partially released layer."""
    seen = {}

    def links(raw):
        return [visit(module) for module in IMPORT.findall(raw.decode("utf8"))
                if module.startswith("Quartic75.Exterior.")]

    def visit(module):
        if module not in seen:
            rel = module.replace(".", "/")
            raw = files["lean/" + rel + ".lean"]
            obj = objects[rel + ".olean"]
            stamp = (module, digest(raw), digest(obj), links(raw))
            seen[module] = digest(json.dumps(stamp).encode())
        return seen[module]

    return {name: links(files[source(opt, name)]) for name in graph}


def compile_extension(project, files, graph, objects, opt):
    build = project / LIB
    (build / "Quartic75" / opt.layer).mkdir(parents=True)
    lean, env, version = environment(files.get("lean/lake-manifest.json"), build, opt)
    args = [lean, "-DwarningAsError=true"]
    for name, raw in objects.items():
        if name != "Quartic75.olean":
            (build / name).parent.mkdir(parents=True, exist_ok=True)
            (build / name).write_bytes(raw)
    # A Full module may be checked early against an earlier Exterior release.
    # Earlier layers retain their complete pins. Exterior imports and every
    # one of their Exterior dependencies are identified by source AND object
    # hashes. Local imports also enter the key recursively as usual.
    pinned = opt.previous
    links = {}
    if opt.layer == "Full" and not opt.core_only:
        require(pinned[-1].layer == "Exterior", "Missing Exterior layer")
        pinned = pinned[:-1]
        links = exterior_links(files, objects, graph, opt)
    stamp = (version, digest(Path(lean).read_bytes()), OLD_ZIP, OLD_OBJECTS,
             *(h for rel in pinned for h in (rel.archive_hash, rel.log_hash)), args[1])
    # These modules need only the installed Lean toolchain and other
    # such modules. Their staged imports and cache stamps are identical
    # before and after the release of the preceding layer.
    core_stamp = ("Lean-only", opt.layer, version, stamp[1], args[1])
    core_env = dict(env, LEAN_PATH=str(build))
    order = list(graphlib.TopologicalSorter(graph).static_order())
    core = set()
    for name in order:
        imports = IMPORT.findall(files[source(opt, name)].decode("utf8"))
        deps = {"Lean"} | {f"Quartic75.{opt.layer}.{k}" for k in graph[name] if k in core}
        if set(imports) <= deps:
            core.add(name)
    require(not opt.core_only or core == set(order), "A target needs more than the Lean distribution")
    verified = {}

    def check(name):
        rel = Path(source(opt, name)).relative_to("lean")
        sha = digest((project / rel).read_bytes())
        context = stamp if not links else (*stamp, "Exterior imports", links[name])
        if name in core:
            context = core_stamp
        limits = []
        if opt.layer == "Full" and re.fullmatch(r"FOVer[0-9]+", name):
            limits = ["-M4800", "-s65536", "-j1"]
            context = (*context, *limits)
        key = digest(json.dumps((context, name, sha, [verified[k][:2] for k in graph[name]])).encode())
        obj = build / rel.with_suffix(".olean")
        cache = opt.cache / (key + ".olean")
        expected = cache.with_suffix(".sha256")
        if not opt.fresh and cache.exists() and expected.exists():
            data = cache.read_bytes()
            require(digest(data) == expected.read_text().strip(), "Corrupt cache for " + name)
            obj.write_bytes(data)
            mode = "REUSE"
        else:
            require(name not in opt.reuse and not any(name.startswith(p) for p in opt.reuse_prefix),
                    "No verified previous build for " + name)
            run(args + limits + ["-o", str(obj), rel.as_posix()], project,
                core_env if name in core else env)
            data = obj.read_bytes()
            require(bool(data), "Missing object for " + name)
            cache.write_bytes(data)
            expected.write_text(digest(data))
            mode = "BUILD"
        print(mode, name, flush=True)
        return key, digest(data), sha, mode

    # Give the costly kernel reductions a head start; prioritize their
    # dependencies as well. The panel concurrency cap still applies.
    rank = {name: 100 if is_panel(name) else 0 for name in order}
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
                heavy = sum(is_panel(job) for job in pending.values())
                runs = sum(job.startswith("RCRun") for job in pending.values())
                name = next((k for k in reversed(ready)
                             if (not is_panel(k) or heavy < opt.panels)
                             and (not k.startswith("RCRun") or runs < 2)), None)
                if name is None:
                    break
                ready.remove(name)
                pending[pool.submit(check, name)] = name
            done, _ = cf.wait(pending, return_when=cf.FIRST_COMPLETED)
            for job in done:
                name = pending.pop(job)
                verified[name] = job.result()
                sorter.done(name)
    if opt.warm:
        return []
    report = [version, "Base archive SHA256 " + OLD_ZIP, "Base object manifest SHA256 " + OLD_OBJECTS]
    for rel in (*opt.previous, *((opt.preceding,) if opt.preceding else ())):
        label = rel.title or rel.layer
        report.extend([label + "75 archive SHA256 " + rel.archive_hash,
                       label + "75 validation report SHA256 " + rel.log_hash])
    report.extend([
              f"{len(objects)-1} base modules reused after source and object checks.",
              "REUSE indicates an earlier build by this script using the same source and dependencies.",
              opt.layer + " module source and object SHA256 digests"])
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
        log = run(args + [opt.audit], project, env)
        for name in [opt.theorem, opt.theorem + "_images", *opt.more_lemmas]:
            axioms = re.findall("'" + re.escape(name) + r"' depends on axioms:\s*\[([^]]*)\]", log)
            require(len(axioms) == 1 and {x.strip() for x in axioms[0].split(",")} <=
                    {"propext", "Classical.choice", "Quot.sound"}, "Axiom audit failed\n" + log)
        print(log, flush=True)
        report.extend([f"Checked {len(verified)} {opt.layer} modules and rebuilt the umbrella with warnings as errors.",
                       "The stated lower bound was checked by lean/" + opt.audit + ".", log.strip()])
    return report


def options(layer, folder, prefixes, previous, root, theorem, count, description, extra_sources=(),
            title="", guide="", preceding=None):
    title = title or layer
    base_name = "quartic75-" + title.lower() + ".zip"
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--warm", action="store_true", help="check ready modules without releasing")
    parser.add_argument("--core-only", action="store_true",
                        help="with --warm and --target, admit Lean and local imports only")
    parser.add_argument("--skip-panels", action="store_true",
                        help="omit panel checks and their dependents from --warm")
    parser.add_argument("--target", action="append", default=[],
                          help="check a module and its imports from the staged sources. "
                               "Accepts a * suffix, e.g. 'LLBatch*' (repeatable, with --warm)")
    parser.add_argument("--fresh", action="store_true", help=f"ignore stored {layer} builds")
    parser.add_argument("--reuse-prefix", action="append", default=[],
                        help="require existing verified objects for this prefix (repeatable)")
    parser.add_argument("--reuse", nargs="+", default=[],
                        help="require existing verified objects for these module names")
    parser.add_argument("--jobs", type=int, default=2, choices=range(1, 4 if layer == "Center" else 5))
    parser.add_argument("--panels", type=int, default=1, choices=range(1, 3 if layer == "Center" else 5),
                        help="limit simultaneous large integer panel checks")
    parser.add_argument("--root", default=root)
    parser.add_argument("--also", action="append", default=[], help="additional umbrella import")
    parser.add_argument("--prefix", action="append", default=[], help="additional module prefix")
    parser.add_argument("--theorem", default=theorem)
    parser.add_argument("--count", type=int, default=count)
    parser.add_argument("--archive", default=base_name)
    parser.add_argument("--guide", default=guide or title.upper() + ".txt")
    parser.add_argument("--audit", default="Audit" + title + ".lean")
    opt = parser.parse_args()
    opt.layer, opt.here, opt.previous = layer, folder, previous
    opt.title, opt.preceding = title, preceding
    opt.cache = folder / ".verify"
    opt.out = (folder if layer == title else folder.parent / (title + "75")) / "output"
    prior_roots = root_list(preceding) if preceding else []
    opt.roots = list(dict.fromkeys(prior_roots + opt.also + [opt.root]))
    require(all(re.fullmatch(ID, x) for x in opt.prefix), "Invalid --prefix")
    require(all(re.fullmatch(ID, x) for x in opt.reuse_prefix), "Invalid --reuse-prefix")
    require(not (opt.fresh and (opt.reuse or opt.reuse_prefix)), "--fresh conflicts with --reuse")
    locations = [(folder, list(prefixes) + opt.prefix), *extra_sources]
    opt.local = modules([p for _, names in locations for p in names])
    opt.source_dirs = [(path, modules(names)) for path, names in locations]
    require(not opt.target or opt.warm, "Use --warm with --target")
    require(not opt.core_only or (opt.warm and opt.target), "Use --warm and --target with --core-only")
    targets = []
    for pattern in opt.target:
        require(re.fullmatch(ID + r"\*?", pattern), "Invalid target " + pattern)
        names = [p.stem for p in local_paths(opt, pattern)]
        require(names, "No module matching " + pattern)
        targets.extend(names)
    opt.target = list(dict.fromkeys(targets))
    require(all(opt.local.fullmatch(k) for k in opt.roots + opt.target), "Invalid local module name")
    require(not opt.skip_panels or opt.warm, "Use --warm with --skip-panels")
    require(all(re.fullmatch(ID, part) for part in opt.theorem.split(".")), "Invalid theorem name")
    require(24 <= opt.count < 75 or (opt.count == 75 and layer == "Full"),
            "Use a reviewed proof guide and update the README for larger counts")
    require(re.fullmatch(r"[a-z][a-z0-9_-]*\.zip", opt.archive), "Invalid archive name")
    require(re.fullmatch(ID + r"\.txt", opt.guide), "Invalid guide name")
    require(re.fullmatch(ID + r"\.lean", opt.audit), "Invalid audit name")
    opt.report = "validation.txt" if opt.archive == base_name else opt.archive[:-4] + "-validation.txt"
    return opt


def main(layer="Center", folder=HERE, prefixes=("CC", "WC"), previous=PREVIOUS,
         root="WCTwentyFour", theorem="Center75.twenty_four", count=24, description=__doc__,
         extra_sources=(), more_lemmas=(), more_guides=(), title="", guide="", preceding=None,
         more_tools=(), audit_examples=""):
    opt = options(layer, folder, prefixes, previous, root, theorem, count, description,
                  extra_sources, title, guide, preceding)
    opt.more_lemmas, opt.more_guides = more_lemmas, more_guides
    opt.more_tools, opt.audit_examples = more_tools, audit_examples
    sys.stdout.reconfigure(encoding="utf8")
    files, objects = ({}, {}) if opt.core_only else baseline(opt)
    original = files.copy()
    graph = collect(files, opt)
    require(graph, "No modules selected for checking")
    print("Checking", len(graph), layer, "modules.", flush=True)
    opt.cache.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=opt.cache, prefix="src") as tmp:
        stage = Path(tmp)
        archive = stage / opt.archive
        with zipfile.ZipFile(archive, "w") as z:
            for name, raw in sorted(files.items()):
                z.writestr(zipfile.ZipInfo(name), raw, compress_type=zipfile.ZIP_DEFLATED)
        with zipfile.ZipFile(archive) as z:
            z.extractall(stage)
        for name, raw in files.items():
            require((stage / name).read_bytes() == raw, "Extraction mismatch " + name)
        report = compile_extension(stage / "lean", files, graph, objects, opt)
        if opt.warm:
            print("Early check only. No release produced.")
            return
        collect(original, opt)
        require(files == original, "Sources changed during validation. Run again.")
        sha = digest(archive.read_bytes())
        report.append(sha + "  " + archive.name)
        output = stage / opt.report
        output.write_bytes(("\n".join(report) + "\n").encode())
        opt.out.mkdir(parents=True, exist_ok=True)
        # Keep a pinned validation log intact on an otherwise identical recheck.
        old_zip = opt.out / archive.name
        old_log = opt.out / output.name
        if old_zip.is_file() and old_log.is_file() and digest(old_zip.read_bytes()) == sha:
            def normalize(data):
                return re.sub(rb"^(BUILD|REUSE) (?=[0-9a-f]{64} )", b"", data, flags=re.M)

            if normalize(old_log.read_bytes()) == normalize(output.read_bytes()):
                print("Rechecked the existing archive and validation report.")
                print(report[-1])
                return
        archive.replace(opt.out / archive.name)
        output.replace(opt.out / output.name)
        print(report[-1])


if __name__ == "__main__":
    main()
