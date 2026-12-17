"""Test all packaged file hashes, compile from extraction, issue a receipt."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import stage as s
import gzip,tarfile,tempfile,io,subprocess,zipfile,os,re
import fitz
here=s.here;tmp=s.stage.parent;out=here/'output'
num=(s.anc/'numerics.sha256').read_bytes()
assert s.sha(num)=='491631a549da798794980ac68731de6cebaa396c0aaf33820c7ce4bde6782708'
run=(tmp/'run.log').read_text('utf8')
assert run.strip().endswith('14 full commands passed')
assert run.count("32 numerical inputs match the manifest")==2
archive=s.top/'Full75'/'output'/'quartic75-arxiv.tar.gz'
real=s.sha(archive.read_bytes())+"  "+archive.name
assert real in (archive.parent/'SHA256SUMS').read_text().splitlines()
files={
 'anc/README.txt':(here/'README.txt').read_bytes(),
 'anc/numerics.sha256':num,
 'main.tex':(here/'main.tex').read_bytes(),
 'regions.pdf':(here/'regions.pdf').read_bytes()}
for line in num.decode('utf8').splitlines():
 h,f=line.split('  ')
 data=(s.anc/f).read_bytes()
 assert h==s.sha(data),f
 if not f.startswith("Paper75/"):
  src=here/f if f=='check_all.py'else s.top/f
  assert data==src.read_bytes(),f
 files['anc/'+f]=data
with tarfile.open(archive,'r:gz')as src:
 for m in src:
  name='anc/Paper75/arxiv/'+m.name
  if not m.isfile():continue
  if name in files:
   assert files[name]==src.extractfile(m).read(),m.name
  if '/'not in m.name or m.name=='anc/README.txt':
   files[name]=src.extractfile(m).read()
for d,ss in s.proof.items():
 for n in ss.split():
  p=d+'/'+n;v=(s.top/p).read_text('utf8')
  if p=='After75/wider/README.md':
   v=v.replace(' [A separate parameter search](RETUNE.md)\nexplores higher-order contacts numerically.','')
   v=v.replace('The file screen.py is an optional','The omitted file screen.py was an optional')
  if p=='After75/negative/RESULTS.txt':
   v=v.replace('  python -I -B scan.py 80','  [An optional exploratory scan is omitted in this distribution.]')
  files['anc/'+p]=v.encode('utf8')
for k,v in files.items():
 if k.endswith(".md"):
  for u in re.findall(r"\]\(([^)\s]+)\)",v.decode('utf8')):
   if ":" in u:continue
   n=os.path.normpath(str(Path(k).parent/u.split('#')[0])).replace("\\","/")
   assert n in files,(k,n)
print(len(files),'article files and proof dependencies')
stem="quartic75-count"
name=stem+".tar.gz";tf=tmp/name
with open(tf,'wb')as t,gzip.GzipFile(filename='',mode='wb',fileobj=t,mtime=0)as z,tarfile.open(fileobj=z,mode='w',format=tarfile.USTAR_FORMAT)as w:
 for k in sorted(files):
  b=files[k]
  h=tarfile.TarInfo(k); h.size=len(b); h.mode=0o644
  w.addfile(h,io.BytesIO(b))
def tex(loc):
 p=subprocess.run(["tectonic","-C","--keep-logs","main.tex"],cwd=loc,
                  capture_output=True,text=True,encoding='utf-8',errors='replace')
 if p.returncode:print(p.stdout,p.stderr)
 p.check_returncode()
 log=(loc/"main.log").read_text(encoding="utf8")
 assert not re.search(r'Overfull|undefined|Missing character|Citation .* warning',log)
 return (loc/"main.pdf").read_bytes()
def check_font(doc):
 fonts={t[0] for p in doc for t in p.get_fonts()}
 for f in fonts:assert len(doc.extract_font(f)[3])>0
 return len(fonts)
with tempfile.TemporaryDirectory(dir=tmp) as root:
 a=Path(root)
 with tarfile.open(tf,"r:gz")as src:
  assert sorted(src.getnames())==sorted(files)
  src.extractall(a,filter='data')
 for k,v in files.items():
  assert v==(a/k).read_bytes(),k
 # Run a quick subset from the extracted sources. The full run was on byte-identical numerics.
 p=subprocess.run([sys.executable,'-I','-B','check_all.py','--smoke'],
                  cwd=a/'anc',capture_output=True,text=True,encoding="utf8",errors='replace')
 if p.returncode: print(p.stdout,p.stderr)
 p.check_returncode()
 print(p.stdout)
 b=tex(a); d=fitz.open(stream=b,filetype='pdf')
 assert len(d)==9 and len(d.get_toc())==8
 assert all(not w[1].startswith("ink")for w in d.get_toc())
 n=check_font(d)
 print("Supplement",len(d),"pages",n,"embedded fonts")
 o=fitz.open(stream=tex(a/'anc/Paper75/arxiv'),filetype='pdf')
 f=fitz.open(str(s.top/'Full75/output/pdf/quartic75.pdf'))
 assert len(o)==len(f)==34
 for i,j in zip(o,f):
  assert i.get_text()==j.get_text() and i.get_pixmap().samples==j.get_pixmap().samples
 print("Original article exactly matched 34 rendered pages at 72 dpi")
outputs={name:tf.read_bytes(),"pdf/"+stem+".pdf":b}
def metadata(o):
 return "".join(s.sha(o[k])+"  "+k+"\n"for k in sorted(o))
summary=(f'Numerical manifest SHA-256 {s.sha(num)}\n'+real+'\n'
    +'All 32 packaged numerical inputs are byte-identical to those in the run below.\n'
    +'The original article from the archive matched all 34 original pages in text and rendering at 72 dpi.\n'
    +f'Compiled the 9-page supplement from fresh extraction. All {n} fonts are embedded.\n'
    +f'Checked all {len(files)} extracted files byte for byte. Smoke test passed from fresh extraction.\n'
    +metadata(outputs)+'\n'+run)
outputs['validation.txt']=summary.encode("utf8")
reviews=["After75/escape/referee.txt","After75/wider/referee.txt",
 "Next106/transition/fixed_review.txt","Next106/transition/central_review.md",
 "Next106/global/area_review.txt","Next106/global/major/review.txt",
 "Next106/global/rest/review.txt","Next106/global/rest/review.py",
 "Exact75/review.txt","Exact75/escape_review.txt","Exact75/packaging_review.txt",
 "Next106/nearby/review.txt","Exact75/final_review.txt","Exact75/changes.txt"]
if sys.argv[1:]==['--draft']:
 out=tmp/'draft'
else:
 assert s.sha(tf.read_bytes()) in (here/"changes.txt").read_text("utf8")
 zipdata=io.BytesIO()
 with zipfile.ZipFile(zipdata,'w',zipfile.ZIP_DEFLATED)as zz:
  for k in reviews:
   zz.writestr(k,(s.top/k).read_bytes())
 outputs['reviews.zip']=zipdata.getvalue()
outputs['SHA256SUMS']=metadata(outputs).encode('utf8')
for k,v in outputs.items():
 s.write(out/k,v)
 assert (out/k).read_bytes()==v,k
 print(k,len(v))
