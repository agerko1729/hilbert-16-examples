"""Release from the verified, freshly extracted source distribution."""
import hashlib,re,shutil,zipfile,sys
from pathlib import Path
import pymupdf as pdf
root=Path(__file__).resolve().parents[1]
rc=root/"tmp"/sys.argv[1]
review=root/"review"
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
mods = 1 + len(list((root/'lean/Quartic75').rglob('*.lean')))
checks = (root/'lean/Audit.lean').read_text('utf8').count('#print axioms')
assert f"{mods} Lean modules and {checks} theorem axiom checks passed." in (rc/'lean-results.txt').read_text('utf8')
assert '12 even coefficient bounds for Lean and 12 odd cross-checks passed.' in (rc/'verifier.txt').read_text('utf8')
assert 'All eight floors and both finite tail inequalities passed.' in (rc/'short-chord.txt').read_text('utf8')
assert "All arithmetic checks passed for the fixed field (75 hyperbolic brackets)." in (rc/'verifier.txt').read_text("utf8")
for line in (rc/'files.sha256').read_text().splitlines():
    expected,item=line.split('  ')
    p=root/'arxiv'/item if not item.startswith("anc/lean/") else root/item[4:]
    assert sha(p)==sha(rc/'extracted'/item)==expected,item
paper=pdf.open(rc/"main.pdf")
text=(rc/'extracted/main.tex').read_text(encoding='utf8')
abstract=" ".join(text.split(r"\begin{abstract}")[1].split(r"\end{abstract}")[0].split())
authors=paper.metadata['author'] or "Blank pending human authorship and consent"
assert paper.metadata['title'].startswith("A planar quartic")
metadata=("Title\n"+paper.metadata["title"]+"\n\nAuthors\n"+authors+
"\n\nProposed primary category\nmath.DS\n\nComments\n"+
str(len(paper))+" pages, 1 figure. Exact coefficients, Python verifier and partial Lean formalization included as ancillary files.\n\nAbstract\n"+
abstract+"\n")
out=root/'output'
(out/'pdf').mkdir(exist_ok=True,parents=True)
shutil.copyfile(rc/'main.pdf',out/'pdf/quartic75.pdf')
for name in ('quartic75-arxiv.tar.gz','quartic75-lean.zip','files.sha256'):
    shutil.copyfile(rc/name,out/name)
shutil.copyfile(root/'tmp/r3/files.sha256',review/'round-3-files.txt')
(out/"arxiv-metadata.txt").write_text(metadata,encoding='utf8',newline='\n')
with zipfile.ZipFile(out/'quartic75-reviews.zip','w',compression=zipfile.ZIP_DEFLATED) as z:
    for p in sorted(review.glob('*.txt')): z.write(p,p.name)
    z.write(rc/'files.sha256','release-files.sha256')
    z.write(rc/'verifier.txt','release-python.txt')
    z.write(rc/'short-chord.txt','release-integer.txt')
    z.write(rc/'lean-results.txt','release-lean.txt')
assert zipfile.ZipFile(out/'quartic75-reviews.zip').testzip() is None
shutil.copyfile(review/'decisions.txt',out/'reviews.txt')
checks=''.join(sha(p)+'  '+p.relative_to(out).as_posix()+'\n'for p in sorted(out.rglob('*')) if p.is_file() and p.name!='SHA256SUMS')
(out/'SHA256SUMS').write_bytes(checks.encode())
print(checks)
