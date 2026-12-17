"""Construct the journal distribution from the two verified paper releases."""
from pathlib import Path, PurePosixPath
import hashlib
import io
import os
import sys
import tarfile
import zipfile
from tempfile import TemporaryDirectory
if not __debug__:
    raise RuntimeError("Assertions must be enabled")
if os.name == "nt":
    import ctypes
    k=ctypes.windll.kernel32
    k.SetErrorMode(k.GetErrorMode()|3)

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
F=ROOT/'Full75'/'output'
C=ROOT/'Exact75'/'output'
TMP=HERE/'tmp'
OUT=HERE/'output'
S=TMP/'submission'
A=TMP/'author-materials'
SHA='SHA256SUMS.txt'
for p in (S,A,OUT,TMP/'pdfs'):
    p.mkdir(exist_ok=True,parents=True)

def sha(b):
    return hashlib.sha256(b).hexdigest()

def manifest(f):
    return {n:d for d,n in (x.split('  ',1) for x in f.read_text('utf8').splitlines())}

def checksums(d):
    return ''.join(f'{sha(v)}  {k}\n' for k,v in sorted(d.items())).encode('utf8')

def check_names(names):
    names=list(names)
    assert len(set(n.casefold() for n in names))==len(names)
    for n in names:
        p=PurePosixPath(n)
        assert p.as_posix()==n and not p.is_absolute()
        assert all(x and x not in ('.','..') for x in p.parts)
        assert all(c not in n for c in ':\\\r\n')
        assert not n.lower().endswith(('.dll','.exe','.olean','.pyc','.o'))

def source(path):
    with tarfile.open(path) as z:
        check_names(z.getnames())
        assert all(e.isfile() for e in z.getmembers())
        return {n:z.extractfile(n).read() for n in z.getnames()}

def archive(path,d,sums=False):
    d=d.copy()
    if sums:
        assert SHA not in d
        d[SHA]=checksums(d)
    check_names(d)
    with zipfile.ZipFile(path,'w') as z:
        for n in sorted(d):
            i=zipfile.ZipInfo(n,(1980,1,1,0,0,0))
            i.create_system=3
            i.external_attr=0o100644<<16
            z.writestr(i,d[n],compress_type=zipfile.ZIP_STORED if n.endswith(
                ('.zip','.gz')) else zipfile.ZIP_DEFLATED,compresslevel=7)
    with zipfile.ZipFile(path) as z:
        assert sorted(z.namelist())==sorted(d)
        for n in d:
            assert z.read(n)==d[n]
    print(path.name,len(d),'files',path.stat().st_size,'bytes',flush=True)

def test_releases():
    for t in (F,C):
        for n,h in manifest(t/'SHA256SUMS').items():
            assert h==sha((t/n).read_bytes()),n
    expanded=manifest(F/'expanded.sha256')
    with zipfile.ZipFile(F/'quartic75-full.zip') as src:
        names=src.namelist()
        check_names(names)
        lean={n for n in names if n.endswith('.lean')}
        assert {'anc/'+n for n in lean}=={n for n in expanded if n.endswith('.lean')}
        assert len(lean)==1413
        for n in names:
            b=src.read(n)
            if n in lean or n in ('lean/tools/check_full.py','lean/tools/field_data.py',
                'coefficients.json','lean/lake-manifest.json','lean/lakefile.toml','lean/lean-toolchain'):
                assert sha(b)==expanded['anc/'+n],n
    print('Release hashes, pinned toolchain, data and all 1413 Lean source hashes match.')

def produce():
    test_releases()
    data={}
    m=source(F/'quartic75-arxiv.tar.gz')
    c=source(C/'quartic75-count.tar.gz')
    assert {k:sha(v) for k,v in m.items()}==manifest(F/'files.sha256')
    assert len(m)==88 and len(c)==69
    for n in m:
        other='anc/Paper75/arxiv/'+n
        if other in c:
            assert c[other]==m[n],n
    assert (ROOT/'Fixed75/coefficients.json').read_bytes()==m['anc/coefficients.json']
    for code,orig in [('main',m),('companion',c)]:
        flat={k:v for k,v in orig.items() if '/' not in k}
        assert 'main.tex' in flat
        archive(S/(code+'-source.zip'),flat)
        for n,b in orig.items():
            if n not in flat:
                assert n.startswith('anc/')
                data[code+'/'+n]=b
    design="""Fixed75/design75.py Fixed75/preinputs.py Fixed75/fitinputs.py
    Fixed75/calibration.py Fixed75/inputs.py Fixed75/periods.py Fixed75/current75.json
    Fixed75/geometry.json Fixed75/coefficients.json Twist/ordinary75.py Alien/finite_contact.py
    Paper75/dev/figure.py Exact75/figure.py"""
    for n in design.split():
        data['optional/'+n]=(ROOT/n).read_bytes()
    data['optional/Paper75/arxiv/anc/coefficients.json']=m['anc/coefficients.json']
    with zipfile.ZipFile(F/'quartic75-reviews.zip') as z:
        data['main/anc/period_crosscheck.py']=z.read('extension/period_crosscheck.py')
    with zipfile.ZipFile(C/'reviews.zip') as z:
        data['companion/anc/Next106/global/rest/review.py']=z.read('Next106/global/rest/review.py')
    data['READ-ME.txt']=(HERE/'code-readme.txt').read_bytes()
    archive(S/'verification.zip',data,True)
    for src in (F/'pdf/quartic75.pdf',C/'pdf/quartic75-count.pdf', F/'quartic75-full.zip'):
        (S/src.name).write_bytes(src.read_bytes())
    print('Complete source and proof packages created.',flush=True)
if __name__=='__main__':
    produce()
