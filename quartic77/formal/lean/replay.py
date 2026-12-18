"""Recompile the local sources used by the selected Lean audit and check its axiom report.

Run from this directory via "lake env python replay.py".
The Mathlib dependency cache is required. Local proof objects are rebuilt
in a temporary directory, independently of both projects' Lake build trees.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
ROOTS = {"Quartic77": ROOT, "Quartic75": ROOT.parents[2] / "quartic75/formal/lean"}
def module(name):
    return Path(name.replace(".", "/")+".lean")
def sourcedir(name):
    return ROOTS.get(name.split(".")[0], ROOT)
def source(name):
    return sourcedir(name) / module(name)
def closure(target="Audit"):
    todo = [target]
    graph = {}
    while todo:
        name = todo.pop()
        if name in graph: continue
        s = source(name).read_text(encoding="utf-8")
        imports = re.findall(r"^(?:(?:public|meta) )*import (Quartic7[57][.\w]*)", s, re.M)
        graph[name] = imports
        todo.extend(imports)
    return graph

def compile_all(root,graph,jobs,target="Audit"):
    pkg = ROOT / ".lake/packages"
    search = [root] + [p/".lake/build/lib/lean" for p in sorted(pkg.iterdir())]
    env = dict(os.environ,LEAN_NUM_THREADS="1",LEAN_PATH=os.pathsep.join(map(str,search)))
    def check(name):
        out = root/module(name).with_suffix(".olean")
        out.parent.mkdir(exist_ok=True, parents=True)
        p = subprocess.run(["lean","-s65536","-j1","-DwarningAsError=true",
                            "-o", str(out),str(module(name))],
                           cwd=sourcedir(name),env=env,capture_output=True,encoding="utf-8")
        if p.returncode: raise RuntimeError(name+"\n"+p.stdout+p.stderr)
        return p.stdout
    sort = TopologicalSorter(graph)
    sort.prepare()
    audit = None
    with ThreadPoolExecutor(jobs) as pool:
        pending = {}
        while sort.is_active():
            for name in sort.get_ready():pending[pool.submit(check,name)] = name
            finished,_=wait(pending,return_when=FIRST_COMPLETED)
            for future in finished:
                name=pending.pop(future)
                result=future.result()
                if name==target: audit=result
                sort.done(name)
                print(name,flush=True)
    return audit

def check_axioms(audit,target="Audit"):
    expected = re.findall(r"^#print axioms ([\w.]+)",source(target).read_text(encoding="utf-8"),re.M)
    actual = re.findall(r"'([\w.]+)' depends on axioms:\s*\[([^\]]*)\]",audit)
    allowed = {"propext","Classical.choice","Quot.sound"}
    if not expected or [name for name,_ in actual]!=expected:
        raise ValueError("Incomplete audit transcript")
    for name,axioms in actual:
        if set(re.findall(r"[^,\s]+",axioms))-allowed:
            raise ValueError(name+" uses additional axioms: "+axioms)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--jobs",type=int,default=2)
    action=ap.add_mutually_exclusive_group()
    action.add_argument("--list",action="store_true")
    action.add_argument("--audit-only",action="store_true",
        help="check theorem types and axioms using existing Lean objects")
    ap.add_argument("--out",type=Path,help="write a transcript to this file")
    ap.add_argument("--upper", "--exact", action="store_true",
        help="select the exact count and global coverage results in UpperAudit.lean")
    args=ap.parse_args()
    target="UpperAudit" if args.upper else "Audit"
    graph=closure(target)
    if args.list:
        for name in sorted(graph):print(source(name).relative_to(ROOT.parents[2]).as_posix())
        return
    version=subprocess.check_output(["lean","--version"],text=True).strip()
    print(version, flush=True)
    if args.audit_only:
        label="Axiom report for"
        audit=subprocess.check_output(
            ["lean","-s65536","-j1","-DwarningAsError=true",str(module(target))],
            cwd=ROOT,encoding="utf-8")
    else:
        label="Recompiled"
        with TemporaryDirectory(prefix="audit-", dir=ROOT/".lake") as base:
            audit=compile_all(Path(base),graph,args.jobs,target)
    check_axioms(audit,target)
    n75=sum(name.startswith("Quartic75")for name in graph)
    record=f"{version}\n{label} {len(graph)-n75} local modules and {n75} imports from quartic75.\n\n"+audit
    if args.out:args.out.write_text(record,encoding="utf-8",newline="\n")
    print("Axiom audit passed. Inspect the reported hypotheses for conditional results.")

if __name__=="__main__":main()
