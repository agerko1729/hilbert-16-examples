"""Extend the reviewed article with a verified Lean result. Preserve the baseline."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import compact
import gzip,hashlib,io,re,shutil,sys,tarfile,zipfile,subprocess
import pymupdf as pdf

here=Path(__file__).resolve().parent
base=here.parents[1]/"Paper75"/"output"
out=here.parent/"output"
stage=here/'tmp'
out.mkdir(exist_ok=True)
stage.mkdir(exist_ok=True)
extract=stage/('preview' if '--preview' in sys.argv else 'src')
preview=("--preview" in sys.argv)
def sha(b):return hashlib.sha256(b).hexdigest()
def need(s,key):
    if not s:raise ValueError(key)
def manifest(path):
    return dict((name,h)for h,name in [line.split("  ",1) for line in path.read_text().splitlines()])
for k,h in manifest(base/'SHA256SUMS').items():
    need(sha((base/k).read_bytes())==h,k)
old=manifest(base/'files.sha256')
files={}
with tarfile.open(base/"quartic75-arxiv.tar.gz") as t:
    for entry in t:
        k=entry.name
        b=t.extractfile(entry).read()
        need(sha(b)==old[k],k)
        files[k]=b
need(files.keys()==old.keys(),"missing or additional files")
scope=(here/'scope.tex').read_text('utf8')
rep=r'\paragraph{Scope of the Lean verification.}'
tail=r'\paragraph{Use of computational tools.}'
p=files['main.tex'].decode('utf8')
files['main.tex']=(p[:p.index(rep)]+scope.rstrip()+"\n\n"+p[p.index(tail):].replace("partial Lean formalization","Lean proof of the main theorem")).encode('utf8')
ending = "Explicit bounds on the displacements and their first\nderivatives establish all these counts for the same field."
revised = "We bound the displacements and their first derivatives\nexplicitly and give a Lean proof of the lower bound."
need(files["main.tex"].count(ending.encode()) == 1,"abstract")
files["main.tex"]=files["main.tex"].replace(ending.encode(),revised.encode())
key="low_slope.tex"
need(files[key].count(b"$siI'(h)>") == 1,"slope sign")
files[key]=files[key].replace(b"$siI'(h)>", b"$s_R i I'(h)>")
anc=files['anc/README.txt'].decode('utf8')
anc=anc.replace("The cycle count has not been verified end to end in Lean.\nSee lean/README.txt for the exact scope and instructions.",
   "Lean proves the lower bound of 75 for\nthis field with no outstanding hypotheses. See lean/FULL.txt for the\nproof. The original guide in lean/README.txt predates this result.")
need("lean/FULL.txt" in anc,'ancillary readme')
files["anc/README.txt"]=anc.encode('utf8')
if not preview:
    zfile=out/'quartic75-full.zip'
    need(sha(zfile.read_bytes())+'  '+zfile.name in (out/'validation.txt').read_text('utf8'),'validation')
    with zipfile.ZipFile(zfile)as z:
        for k in z.namelist():
            if k=='README.txt':continue
            v=z.read(k)
            key='anc/'+k
            if key in files and k!='lean/Quartic75.lean':
                need(files[key]==v, "source difference "+k)
            files[key]=v
    need('anc/lean/Quartic75/Full/FOSeventyFive.lean' in files and 'anc/lean/AuditFull.lean' in files,'entry points')
    top=b"This is the original project guide. The extension in this archive\nproves a lower bound of 75 hyperbolic cycles unconditionally. See\nFULL.txt for its scope, proof guide and build instructions.\n\n"
    files['anc/lean/README.txt']=top+files['anc/lean/README.txt']
expanded=files.copy()
if not preview:
    files=compact.encode(expanded)
    for k in ("anc/README.txt","anc/lean/FULL.txt"):
        expanded[k]=files[k]
    print(len(files),"compact members,",sum(map(len,files.values())),"bytes expanded")
packed=stage/"quartic75-arxiv.tar.gz"
with gzip.GzipFile(str(packed),mode="wb",mtime=0) as gz, tarfile.open(fileobj=gz,mode='w',format=tarfile.USTAR_FORMAT)as t:
    for k,v in sorted(files.items()):
        item=tarfile.TarInfo(k)
        item.size=len(v)
        item.mode=0o644
        t.addfile(item,io.BytesIO(v))
with tarfile.open(packed) as t:
    need(sorted(t.getnames())==sorted(files),'contents')
    t.extractall(extract,filter="data")
for k,v in files.items():
    need((extract/k).read_bytes()==v,k)
subprocess.run(['tectonic','-C','--keep-logs','--outdir',str(stage),'main.tex'],cwd=extract,check=True)
log=(stage/'main.log').read_text(encoding='utf8')
need(not re.search(r'Overfull|undefined references|undefined on input line|Missing character|Rerun to get',log), 'TeX issues')
before=pdf.open(base/"pdf/quartic75.pdf")
after=pdf.open(stage/"main.pdf")
need(len(before)==len(after),'unexpected page count')
need('Full75.seventy_five' in ''.join(p.get_text()for p in after),"missing theorem")
changed=[]
for j,(p,q) in enumerate(zip(before,after)):
    if p.get_pixmap(dpi=90).samples==q.get_pixmap(dpi=90).samples:continue
    changed.append(j+1)
    q.get_pixmap(dpi=120).save(str(stage/f'page{j+1}.png'))
print("Changed pages",changed,flush=True)
after.close()
before.close()
if preview:sys.exit()
(out/'pdf').mkdir(exist_ok=True)
shutil.copyfile(stage/'main.pdf',out/'pdf'/'quartic75.pdf')
shutil.copyfile(packed,out/packed.name)
metadata=(base/"arxiv-metadata.txt").read_text("utf-8").replace(
    "partial Lean formalization","Lean proof of the lower bound")
metadata=metadata.replace(ending.replace("\n"," "),revised.replace("\n"," "))
need(revised.replace("\n"," ") in metadata, "abstract metadata")
(out/"arxiv-metadata.txt").write_bytes(metadata.encode("utf-8"))
(out/'expanded.sha256').write_bytes(''.join(sha(v)+'  '+k+'\n'for k,v in sorted(expanded.items())).encode())
(out/'files.sha256').write_bytes(''.join(sha(v)+'  '+k+'\n'for k,v in sorted(files.items())).encode())
print(len(files),'archive members')
