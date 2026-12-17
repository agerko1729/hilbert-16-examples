"""Verify reconstruction of the exact Lean sources from the compact archive."""
from pathlib import Path
import hashlib, os, subprocess, sys, tarfile, tempfile, zipfile
HERE = Path(__file__).resolve().parent
OUT = HERE.parent/"output"
if os.name=="nt":
    import ctypes
    k=ctypes.windll.kernel32
    k.SetErrorMode(k.GetErrorMode()|3)
def sha(b):return hashlib.sha256(b).hexdigest()
def need(ok,why):
    if not ok: raise ValueError(why)
def manifest(name):
    return {k:h for h,k in (s.split("  ",1) for s in (OUT/name).read_text().splitlines())}
tar=OUT/"quartic75-arxiv.tar.gz"
src=OUT/"quartic75-full.zip"
logs=[]
def log(s):
    print(s,flush=True)
    logs.append(s)
log(sha(tar.read_bytes())+"  "+tar.name)
log(sha(src.read_bytes())+"  "+src.name)
compact=manifest('files.sha256')
expanded=manifest('expanded.sha256')
with tempfile.TemporaryDirectory(dir=HERE/'tmp') as d:
    dest = Path(d)
    with tarfile.open(tar) as t:
        need(sorted(t.getnames()) == sorted(compact),"source file list")
        t.extractall(dest,filter="data")
    for k,h in compact.items():
        need(sha((dest/k).read_bytes())==h,k)
    log("Extracted %d files of %d bytes."%(len(compact),sum((dest/k).stat().st_size for k in compact)))
    anc = dest/"anc"
    def run(job):
        args,lines,sentinel=job
        cmd=[sys.executable,"-I","-B",*args]
        r=subprocess.run(cmd,cwd=anc,text=True,capture_output=True)
        if r.returncode: print(r.stdout,r.stderr,flush=True)
        r.check_returncode()
        need(sentinel in r.stdout, "unexpected output from "+args[0])
        tag=" ".join([Path(args[0]).name,*args[1:]])
        return "python -I -B "+tag+" succeeded.\n"+"\n".join(r.stdout.strip().splitlines()[-lines:])
    for extra in ([],["--check"]):
        log(run((["read_lean.py"]+extra,1,"modules.")))
    log(run((["compare_field.py"],4,"All 90 rational entries")))
    period=HERE.parent/"review"/"period_crosscheck.py"
    log(sha(period.read_bytes())+"  period_crosscheck.py")
    from concurrent.futures import ThreadPoolExecutor
    # The only writer creates seven FOTab files. Neither reader uses these.
    jobs=[(["make_full.py"],1,"Verified all seven"),
          (["check.py"],1,"(75 hyperbolic brackets)"),
          ([str(period),"--anc","."],2,"Both finite polynomial approximations agree")]
    with ThreadPoolExecutor(max_workers=3) as pool:
        for result in pool.map(run,jobs):log(result)
    log(run((["make_full.py","--check"],1,"Verified all seven")))
    for k,h in expanded.items():
        need(sha((dest/k).read_bytes())==h,k)
    expected={k.removeprefix('anc/')for k in expanded if k.startswith('anc/lean/')and k.endswith('.lean')}
    with zipfile.ZipFile(src)as z:
        need(expected=={k for k in z.namelist() if k.endswith('.lean')},"Lean file list")
        for k in z.namelist():
            if k in ["README.txt","lean/README.txt","lean/FULL.txt"]:continue
            need(z.read(k)==(dest/'anc'/k).read_bytes(),k)
    log("%d Lean sources match the standalone proof byte for byte."%len(expected))
    log("The input, pinned dependencies and digit checker also match.")
(OUT/'reconstruction.txt').write_bytes(("\n".join(logs)+"\n").encode("utf8"))
