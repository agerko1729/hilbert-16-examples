import sys,hashlib,tarfile
from pathlib import Path
here=Path(__file__).resolve().parent
top=here.parent
stage=here/"tmp"/"pdfs"/"package"
anc=stage/"anc"
numeric={
 "After75/escape":"check_scalars.py clearance.py",
 "After75/negative":"low.py saddle.py peaks.py",
 "After75/wider":"checkwide.py",
 "Next106/transition":"anchors.py disks.py four.py middle.py prime.py sandwich.py",
 "Next106/global":"geometry.py",
 "Next106/global/major":"major.py",
 "Next106/global/rest":"checkrest.py"}
proof={
 "After75/escape":"barrier.tex clearance.tex",
 "After75/negative":"RESULTS.txt",
 "After75/wider":"README.md RETURN.md",
 "Next106/transition":"fixed.md central.md",
 "Next106/global":"area.md",
 "Next106/global/major":"major.txt",
 "Next106/global/rest":"README.md",
 "Next106/nearby":"barriers.md central.md"}
def sha(b):return hashlib.sha256(b).hexdigest()
def write(f,b):
 f.parent.mkdir(parents=True,exist_ok=True)
 f.write_bytes(b)
def numerical():
 files={'check_all.py':(here/'check_all.py').read_bytes()}
 archive=top/'Full75'/'output'/'quartic75-arxiv.tar.gz'
 real=sha(archive.read_bytes())+"  "+archive.name
 assert real in (archive.parent/'SHA256SUMS').read_text().splitlines()
 pre='Paper75/arxiv/'
 raw=top/pre/'anc'
 with tarfile.open(archive,'r:gz')as src:
  for m in src:
   if m.isfile() and m.name.startswith('anc/') and (raw/m.name[4:]).is_file() and m.name!='anc/README.txt':
    b=src.extractfile(m).read()
    p=raw/m.name[4:]
    assert b.replace(b'\r\n',b'\n')==p.read_bytes().replace(b'\r\n',b'\n'),m.name
    files[pre+m.name]=b
 for k,ss in numeric.items():
  for name in ss.split():
   p=k+"/"+name
   files[p]=(top/p).read_bytes()
 assert pre+'anc/coefficients.json' in files
 hdr="".join(sha(files[k])+"  "+k+"\n"for k in sorted(files))
 for k,b in files.items():write(anc/k,b)
 write(anc/"numerics.sha256",hdr.encode('utf8'))
 print(len(files),"inputs. Manifest SHA-256",sha(hdr.encode()))
if __name__=='__main__':numerical()
