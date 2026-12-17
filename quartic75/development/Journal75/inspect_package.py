from pathlib import Path
import sys, os, subprocess, re
sys.path.insert(0,str(Path(__file__).resolve().parent))
from package import *
import fitz
from PIL import Image

def run(cmd,folder):
    p=subprocess.run(cmd,cwd=folder,capture_output=True,
                     encoding='utf8',errors='replace')
    if p.returncode:
        print(p.stdout[-1400:],p.stderr[-1400:])
    p.check_returncode()
    return p.stdout

def files(arc,dest):
    with zipfile.ZipFile(arc) as z:
        check_names(z.namelist())
        z.extractall(dest)

def tex(cwd):
    run(['tectonic','-C','--keep-logs','main.tex'],cwd)
    log=(cwd/'main.log').read_text(encoding='utf8')
    assert not re.search(r'Overfull|undefined|Missing character|Citation .* warning',log)
    return fitz.open(cwd/'main.pdf')

def serve():
    lines=[]
    def receipt(t):
        print(t, flush=True)
        lines.append(t)
    for f in sorted(S.glob('*')):
        if f.suffix in {'.pdf','.zip'}:
            receipt(f'{sha(f.read_bytes())}  {f.name}')
    with TemporaryDirectory(dir=TMP/'pdfs') as name:
        work=Path(name)
        for tag,pages,stem in [('main',34,'quartic75'),('companion',9,'quartic75-count')]:
            cwd=work/tag
            files(S/(tag+'-source.zip'),cwd)
            with tex(cwd) as a,fitz.open(S/(stem+'.pdf')) as b:
                fonts={t[0] for p in a for t in p.get_fonts()}
                for font in fonts: assert len(a.extract_font(font)[3])>0
                assert len(a)==len(b)==pages
                assert a.get_toc()==b.get_toc()
                assert a.metadata['title']==b.metadata['title']
                assert not a.metadata['author']
                for x,y in zip(a,b):
                    assert x.get_text()==y.get_text(),str(x)
                    assert x.get_pixmap(dpi=144).samples==y.get_pixmap(dpi=144).samples,str(x)
            receipt(f'{tag}-source.zip built alone with cached Tectonic. '
                   f'{pages} pages matched in text and 144 dpi raster and all {len(fonts)} fonts are embedded.')
            dest=TMP/'pdfs'
            for num in [1,2,pages]:
                run(['pdftoppm','-f',str(num),'-l',str(num),'-singlefile',
                     '-scale-to','1200','-png',str(cwd/'main.pdf'),
                     str(dest/(tag+str(num)))],work)
        files(S/'verification.zip',work)
        for n,h in manifest(work/SHA).items():
            assert h==sha((work/n).read_bytes()),n
        for d,path in [('main',F/'quartic75-arxiv.tar.gz'),('companion',C/'quartic75-count.tar.gz')]:
            orig=source(path)
            for n,v in orig.items():
                assert v==(work/d/n).read_bytes(),n
            receipt(f'All {len(orig)} original {d} files recovered byte for byte.')
        f=work/'optional'
        for script,img,tag in [('Paper75/dev/figure.py','Paper75/arxiv/contours.pdf','main'),
                               ('Exact75/figure.py','Exact75/regions.pdf','companion')]:
            run([sys.executable,'-B',script],f)
            with fitz.open(f/img) as a,fitz.open(work/tag/Path(img).name) as b:
                assert len(a)==len(b)==1
                assert a[0].get_pixmap(dpi=144).samples==b[0].get_pixmap(dpi=144).samples
            receipt(f'Regenerated {img} and matched the illustration at 144 dpi.')
        for wd,args,expect in [
          ('main/anc',['read_lean.py'],'1391 modules'),
          ('main/anc',['compare_field.py'],'All 90 rational entries'),
          ('companion/anc/Next106/global/rest',['review.py'],None)]:
            text=run([sys.executable,'-I','-B','-X','utf8',*args],work/wd)
            if expect:assert expect in text,text[-1500:]
            receipt(' '.join(args)+' passed.')
        test_releases()
        assert sha((F/'quartic75-full.zip').read_bytes())==sha((S/'quartic75-full.zip').read_bytes())
        receipt('The standalone archive is unchanged. All 1,413 Lean source hashes agree with the expanded manifest.')
        receipt('Lean was previously checked. This packaging run did not repeat the kernel build.')
    (A/'package-checks.txt').write_text('\n'.join(lines)+'\n',encoding='utf8')
if __name__=='__main__':serve()
