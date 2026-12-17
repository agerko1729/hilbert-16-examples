"""Check extracted Lean sources with the pinned, locally cached dependencies."""
from pathlib import Path
import os,sys,hashlib,subprocess,shutil,re,graphlib,concurrent.futures as pool
base=Path.cwd()
root=Path(sys.argv[1]).resolve()
assert (root/"lake-manifest.json").read_bytes()==(base/"lake-manifest.json").read_bytes()
output=root/".lake"/"build"/"lib"/"lean"
(output/"Quartic75").mkdir(exist_ok=False,parents=True)
dirs=os.environ["LEAN_PATH"].split(os.pathsep)
assert Path(dirs[0]).resolve() == (base/".lake/build/lib/lean").resolve()
dirs[0]=str(output)
assert all(not Path(d).is_relative_to(base) for d in dirs)
os.environ["LEAN_PATH"]=os.pathsep.join(dirs)
os.chdir(root)
paths=[Path('Quartic75.lean'),*sorted(Path('Quartic75').rglob('*.lean'))]
graph={}
for path in paths:
    body=path.read_text("utf8")
    if re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide)\b",body):
        raise ValueError("Unexpected syntax in "+str(path))
    graph[path]=[Path(s.replace('.','/')+'.lean')for s in re.findall(r'^import (Quartic75[.\w]+)',body,re.M)]
def visit(p,s):
    if p not in s:
        s.add(p)
        for dep in graph[p]:visit(dep,s)
    return s
assert visit(Path('Quartic75.lean'),set())==set(paths), set(paths)-visit(Path('Quartic75.lean'),set())
lean=shutil.which("lean")
sys.stdout.reconfigure(encoding="utf8")
def check(path):
    args=[lean,'-DwarningAsError=true']
    if path.name!='Audit.lean':args+=['-o',str(output/path.with_suffix('.olean'))]
    (output/path.parent).mkdir(exist_ok=True,parents=True)
    x=subprocess.run(args+[str(path)],capture_output=True,encoding="utf8",errors="replace")
    if x.returncode: raise ValueError((path,x.returncode,x.stdout,x.stderr))
    print('OK',path.as_posix(),hashlib.sha256(path.read_bytes()).hexdigest(),flush=True)
    return x.stdout
ts=graphlib.TopologicalSorter(graph)
ts.prepare()
pending={}
with pool.ThreadPoolExecutor(max_workers=3) as ex:
    while ts.is_active():
        for f in ts.get_ready():pending[ex.submit(check,f)]=f
        done,_=pool.wait(pending,return_when=pool.FIRST_COMPLETED)
        for fut in done:
            fut.result()
            ts.done(pending.pop(fut))
log=check(Path("Audit.lean"))
print(log)
n=0
for line in log.splitlines():
    if "depends on axioms:" in line:
        allowed={'propext','Classical.choice','Quot.sound'}
        axioms=re.search(r"\[([^]]*)\]",line)
        assert axioms and set(axioms[1].split(', '))<=allowed,line
        n+=1
assert n >= 12 and 'Quartic75.ReturnData' in log
print(f"{len(paths)} Lean modules and {n} theorem axiom checks passed.")
