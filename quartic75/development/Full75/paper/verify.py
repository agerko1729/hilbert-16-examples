"""Final structural and visual comparisons, and combined review record."""
from pathlib import Path
import hashlib,zipfile,sys,re
import pymupdf as mupdf
here=Path(__file__).resolve().parent
base=here.parents[1]/"Paper75"/"output"
out=here.parent/"output"
def sha(b):return hashlib.sha256(b).hexdigest()
def require(b,name):
    if not b:raise ValueError(name)
def files(dir,filename="files.sha256"):
    lines=(dir/filename).read_text().splitlines()
    return {p:h for h,p in (ln.split("  ",1) for ln in lines)}
a,b=files(base),files(out,"expanded.sha256")
expected={"low_slope.tex","main.tex","anc/lean/Quartic75.lean","anc/README.txt","anc/lean/README.txt"}
require(a.keys() <= b.keys() and {s for s in a if a[s]!=b[s]}==expected,'unexpected changes')
res=[]
q=mupdf.open(out/"pdf/quartic75.pdf")
p=mupdf.open(base/"pdf/quartic75.pdf")
prev=here/"tmp"/"preview"/"reviewed.pdf"
pvhash=sha(prev.read_bytes())
require(pvhash in (here.parent/"review"/"reproduction.txt").read_text("utf-8"),"reviewed preview")
pv=mupdf.open(prev)
require(len(q)==len(pv),"preview size")
fontrefs=set()
require(len(q)==len(p)==34 and p.metadata["title"]==q.metadata["title"], "PDF metadata")
for i,(src,dst)in enumerate(zip(p,q),1):
    fontrefs.update(f[0]for f in dst.get_fonts())
    before=src.get_pixmap(dpi=144)
    after=dst.get_pixmap(dpi=144)
    require(pv[i-1].get_pixmap(dpi=144).samples==after.samples,"reviewed preview changed")
    if before.samples!=after.samples:
        res.append(i)
    require(set(l.get("uri","") for l in src.get_links())==set(l.get("uri","")for l in dst.get_links()), "URLs")
    require("??" not in dst.get_text(), "question marks")
require(res==[1,11,33],'unexpected page changes')
require(all(q.extract_font(n)[3] for n in fontrefs),"missing font")
require('Full75.seventy_five' in q[32].get_text(),'theorem')
print('34 pages. 31 match the previous rendering at 144 dpi. Revised pages 1, 11 and 33.')
print('All',len(fontrefs),'fonts embedded. Unchanged URLs and verifier sources.')
require(sha((out/"quartic75-arxiv.tar.gz").read_bytes())+"  quartic75-arxiv.tar.gz" in (out/"reconstruction.txt").read_text(),"compact archive reconstruction")
review=here.parent/"review"
record="""Manuscript changes and theorem verification

The original records in baseline/ cover three rounds of internal
adversarial review and the exact source snapshot then checked. The
abstract now mentions the formal proof. Page 11 labels the sign in
the middle-height slope bound by s_R, as in the table. Page 33
describes the proof in Lean, its scope and the use of Codex. In
the revised PDF, the other 31 pages rendered identically at 144 dpi.
The bibliography and all cited URLs are unchanged.

The files in extension/ document the added theorem, its audit and
additional internal reviews. As in the previous review, reviewers
were AI assistants and some contributed to the work. The reports
identify the scope of the checks. No external peer review or
arXiv submission has taken place.

The Python verifier and coefficient inputs match the files used in
the original run byte for byte. The new Lean module sources were
checked in a fresh extraction, using digest-checked dependency
builds. The new theorems prove the unconditional lower bound of
75 distinct hyperbolic limit cycles and give a family of 75
pairwise disjoint images. The compact source archive was unpacked
and its expanded Lean modules compared byte for byte with the
validated release.
"""
with zipfile.ZipFile(out/"quartic75-reviews.zip","w",compression=zipfile.ZIP_DEFLATED) as z:
    with zipfile.ZipFile(base/"quartic75-reviews.zip") as y:
        for key in y.namelist():
            z.writestr("baseline/"+key,y.read(key))
    qroot=out.parents[1]
    for folder in ["Flow75","Medium75","Center75","Late75","Deep75","Low75","Exterior75","Annular75","Peak75"]:
        z.write(qroot/folder/"output"/"validation.txt","extension/"+folder+"/validation.txt")
    fr=qroot/"Flow75"/"review"
    for path in [fr/"scope.txt",fr/"geometry.txt",qroot/"Center75/review/22.txt",qroot/"Center75/review/24.txt",qroot/"Late75/review/34.txt",qroot/"Deep75/review/36.txt",qroot/"Low75/review/44.txt",qroot/"Annular75/review/57.txt",qroot/"Peak75/review/59.txt",review/"art.txt",review/"challenge.txt",review/"reproduction.txt",review/"response.txt",review/"period_crosscheck.py",out/"files.sha256",out/"expanded.sha256",out/"reconstruction.txt",out/'validation.txt']:
        z.write(path,'extension/'+path.name)
    z.writestr("README.txt",record+"\nAll 34 final pages also matched the internal review preview at 144 dpi.\n"+
          pvhash+"  preview PDF\n"+sha((out/"pdf"/"quartic75.pdf").read_bytes())+"  final PDF\n")
with zipfile.ZipFile(out/'quartic75-reviews.zip')as z:
    require(z.testzip() is None,"review bundle")
(out/"START_HERE.txt").write_bytes((here/"START_HERE.txt").read_bytes())
s=''.join(sha(f.read_bytes())+'  '+f.relative_to(out).as_posix()+'\n'for f in sorted(out.rglob('*'))if f.is_file() and f.name!='SHA256SUMS')
(out/'SHA256SUMS').write_bytes(s.encode())
print(s)
