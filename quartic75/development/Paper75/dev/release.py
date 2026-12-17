"""Make an arXiv source bundle and a standalone Lean archive in a new directory."""
import sys, tarfile, gzip, zipfile, io, re, hashlib, shutil
from pathlib import Path
root=Path(__file__).resolve().parents[1]
dest=root/sys.argv[1]
dest.mkdir(exist_ok=False,parents=True)
A=root/'arxiv'
L=root/'lean'
inc={p for p in A.glob("*.tex")}
def trace(p,found):
    if p in found:return
    found.add(p)
    for name in re.findall(r'\\input\{([^}]+)\}',p.read_text(encoding="utf8")):
        child=(p.parent/(name+".tex")).resolve()
        assert child in inc
        trace(child,found)
found=set()
trace(A/"main.tex",found)
assert found==inc, inc-found
files={p.relative_to(A).as_posix():p.read_bytes() for p in sorted(inc)}
files['contours.pdf']=(A/'contours.pdf').read_bytes()
for p in sorted((A/'anc').iterdir()):
    if p.suffix in ('.py','.json','.txt') and p.is_file():files['anc/'+p.name]=p.read_bytes()
proj=sorted((L/'Quartic75').rglob('*.lean'))
proj+=[L/p for p in ['Quartic75.lean','Audit.lean','lakefile.toml','lake-manifest.json','lean-toolchain','tools/field_data.py','README.txt']]
files.update({'anc/lean/'+p.relative_to(L).as_posix():p.read_bytes() for p in proj})
def sha(b):return hashlib.sha256(b).hexdigest()
def add_hashes(dst):
    return ''.join(sha(files[k])+"  "+k+"\n" for k in sorted(files))
(dest/'files.sha256').write_bytes(add_hashes(dest).encode())
package=dest/'quartic75-arxiv.tar.gz'
with gzip.GzipFile(str(package),mode="wb",mtime=0) as gz:
    with tarfile.open(fileobj=gz,mode='w',format=tarfile.USTAR_FORMAT)as t:
        for name,body in sorted(files.items()):
            entry=tarfile.TarInfo(name)
            entry.size=len(body)
            entry.mode=0o644
            t.addfile(entry,io.BytesIO(body))
with tarfile.open(package,'r:gz')as t:
    assert len(t.getnames())==len(files)
    for entry in t:
        assert entry.isfile() and t.extractfile(entry).read()==files[entry.name]
    t.extractall(dest/'extracted',filter="data")
sources={k[4:]:v for k,v in files.items() if k.startswith('anc/lean/') or k=='anc/coefficients.json'}
zipout=dest/'quartic75-lean.zip'
with zipfile.ZipFile(zipout,mode='w',compression=zipfile.ZIP_DEFLATED)as z:
    for name,body in sorted(sources.items()):
        z.writestr(zipfile.ZipInfo(name),body,compress_type=zipfile.ZIP_DEFLATED)
with zipfile.ZipFile(zipout)as z:
    assert len(z.namelist())==len(sources) and all(z.read(k)==v for k,v in sources.items())
for f in [package,zipout]:
    b=f.read_bytes()
    print(sha(b),f.name,len(b),'bytes')
print(len(files),'archive entries including',len(proj),'Lean project files')
