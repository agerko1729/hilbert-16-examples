"""Assemble and independently reopen the owner ZIP after completion of all checks."""
from pathlib import Path
import sys,re,textwrap,subprocess
sys.path.insert(0,str(Path(__file__).resolve().parent))
from package import *
def metadata():
    ans=[]
    for tag,file,title,kw in [
        ('Main article','main-source.zip','A planar quartic with rational coefficients and at least 75 hyperbolic limit cycles',
         'Hilbert’s sixteenth problem, limit cycles, polynomial vector fields, slow-fast systems, Lean'),
        ('Mathematical supplement','companion-source.zip','Exactly 75 limit cycles in a fixed rational planar quartic',
         'limit cycles, polynomial vector fields, Poincaré return maps, computer-assisted proof')]:
        with zipfile.ZipFile(S/file) as z:
            tex=z.read('main.tex').decode('utf8')
        a=re.search(r'\\begin\{abstract\}(.*?)\\end\{abstract\}',tex,re.S)[1]
        a=a.replace(r'$H(4)\ge75$', 'H(4) ≥ 75').replace(r'\cite{lower}', 'the main article')
        a=' '.join(a.split())
        assert not any(s in a for s in ['$','\\'])
        ans+= [tag, '='*len(tag), title, '', 'Abstract', a, '', 'Suggested keywords',kw,'']
    return ('\n'.join(ans)+'\n').encode('utf8')

def provenance():
    folders=['Flow75','Medium75','Center75','Late75','Deep75','Low75',
      'Exterior75','Annular75','Peak75','Full75','Full75/review','Full75/paper',
      'Paper75/dev','Fixed75','Exact75','Journal75']
    sources=[p for d in folders for p in (ROOT/d).glob('*.py')]
    sources.extend(ROOT/k for k in [
       'After75/negative/scan.py','After75/negative/scan80.txt','After75/wider/screen.py',
       'Twist/ordinary75.py','Alien/finite_contact.py','Full75/paper/scope.tex',
       'Full75/paper/START_HERE.txt','Fixed75/coefficients.json','Fixed75/current75.json',
       'Fixed75/geometry.json'])
    sources.extend(HERE.glob('*.txt'))
    data={p.relative_to(ROOT).as_posix():p.read_bytes() for p in sources}
    data['READ-ME.txt']=(HERE/'development.txt').read_bytes()
    archive(A/'development-sources.zip',data,True)
def deliver():
    test_releases()
    log=(A/'verification-run.txt').read_text('utf8')
    receipts=(A/'package-checks.txt').read_text('utf8')
    assert log.rstrip().endswith('14 full commands passed')
    assert log.startswith(sha((S/'verification.zip').read_bytes()))
    assert 'previously checked' in receipts and '34 pages matched' in receipts and '9 pages matched' in receipts
    provenance()
    outer={'START-HERE.txt':(HERE/'welcome.txt').read_bytes(),
           'verify_bundle.py':(HERE/'verify_bundle.py').read_bytes()}
    sub={p.name:p.read_bytes() for p in S.iterdir() if p.suffix in {'.pdf','.zip'}}
    assert len(sub)==6
    for n,v in sub.items():
        assert sha(v)+'  '+n in receipts,n
    sub['disclosure.txt']=(HERE/'disclosure.txt').read_bytes()
    outer.update({'submission/'+k:v for k,v in sub.items()})
    owner={n:(HERE/n).read_bytes() for n in ('cover-letter.txt','before-submission.txt')}
    for name in ('cover-letter.pdf','cover-letter.tex'):
        owner[name]=(A/name).read_bytes()
    owner['titles-and-abstracts.txt']=metadata()
    for k,v in [('reviews/main.zip',F/'quartic75-reviews.zip'),('reviews/companion.zip',C/'reviews.zip'),
            ('development-sources.zip',A/'development-sources.zip'),
            ('checks/main-lean-validation.txt',F/'validation.txt'),
            ('checks/main-reconstruction.txt',F/'reconstruction.txt'),
            ('checks/main-expanded.sha256',F/'expanded.sha256'),
            ('checks/main-original.sha256',F/'files.sha256'),
            ('checks/companion-validation.txt',C/'validation.txt'),
            ('checks/main-release.sha256',F/'SHA256SUMS'),
            ('checks/companion-release.sha256',C/'SHA256SUMS'),
            ('checks/verification-run.txt',A/'verification-run.txt'),
            ('checks/package-checks.txt',A/'package-checks.txt')]:
        owner[k]=v.read_bytes()
    outer.update({'author-materials/'+k:v for k,v in owner.items()})
    stage=TMP/'quartic75-journal-submission.zip'
    archive(stage,outer,True)
    with zipfile.ZipFile(stage) as z, TemporaryDirectory(dir=TMP) as d:
        assert z.testzip() is None
        z.extractall(d)
        subprocess.run([sys.executable,'-I','-B','verify_bundle.py'],cwd=d,check=True)
        for path in Path(d).rglob('*.zip'):
            with zipfile.ZipFile(path) as inner:
                check_names(inner.namelist())
                assert inner.testzip() is None
        for n,orig in [('quartic75.pdf',F),('quartic75-count.pdf',C)]:
            assert sha(z.read('submission/'+n))==manifest(orig/'SHA256SUMS')['pdf/'+n]
    b=stage.read_bytes()
    final=OUT/stage.name
    assert not final.exists()
    stage.replace(final)
    (OUT/(stage.name+'.sha256')).write_text(sha(b)+'  '+stage.name+'\n',encoding='ascii')
    print(sha(b),final.stat().st_size,final)
if __name__=='__main__':deliver()
