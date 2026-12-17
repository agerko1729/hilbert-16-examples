"""Run the numerical checks of the lower bound and the exact count.
Use python -I -B check_all.py from the ancillary directory. No native builds.
"""
import sys,subprocess,tempfile,hashlib,platform
from pathlib import Path
from time import monotonic
from concurrent.futures import ThreadPoolExecutor,as_completed
import flint
root=Path(__file__).resolve().parent
jobs=[
 ('Next106/transition','middle.py','blocks 268 nodes 15823 full'),
 ('After75/wider','checkwide.py',''),
 ('Next106/global/major','major.py','Full cover 79 blocks 3887 nodes'),
 ('Paper75/arxiv/anc','check.py',''),
 ('After75/escape','check_scalars.py',''),
 ('After75/escape','clearance.py --reference',''),
 ('After75/negative','peaks.py',''),
 ('After75/negative','saddle.py',''),
 ('After75/negative','low.py --reuse-reference',''),
 ('Next106/transition','sandwich.py',''),
 ('Next106/transition','four.py',''),
 ('Next106/transition','anchors.py',''),
 ('Next106/global','geometry.py','Ordered stationary heights and box Hessians passed.'),
 ('Next106/global/rest','checkrest.py','')
]
def run(d,s,point):
    here=root/d
    t=monotonic()
    out=subprocess.run([sys.executable,'-I','-B','-X','utf8',*s.split()],cwd=here,
                       stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                       encoding='utf8',errors='replace')
    if out.returncode or point not in out.stdout or not out.stdout.strip():
        raise RuntimeError(f"{d}/{s} returned {out.returncode}\n{out.stdout}")
    return '%s/%s passed in %.1f s\n   %s'%(d,s,monotonic()-t,out.stdout.strip().splitlines()[-1])
def check_hashes():
    n=0
    for row in (root/'numerics.sha256').read_text().splitlines():
        h,s=row.split('  ')
        p=(root/s).resolve()
        if not p.is_relative_to(root) or hashlib.sha256(p.read_bytes()).hexdigest()!=h:
            raise ValueError('Input changed: '+s)
        n+=1
    print(n,'numerical inputs match the manifest',flush=True)
def main():
    if not __debug__:raise RuntimeError('Use Python with assertions enabled')
    print('Python',platform.python_version(),'python-flint',flint.__version__,flush=True)
    check_hashes()
    if sys.argv[1:]==['--smoke']:
        for d,s,v in jobs[:3]:
            print(run(d,s+' --smoke',''),flush=True)
        print(run(*jobs[-2]))
        return
    if sys.argv[1:] not in ([],['--parallel']):raise ValueError('Use --smoke or --parallel')
    with ThreadPoolExecutor(max_workers=3 if sys.argv[1:] else 1) as pool:
        for result in as_completed([pool.submit(run,*j)for j in jobs]):
            print(result.result(),flush=True)
    check_hashes()
    print(len(jobs),'full commands passed')
if __name__=='__main__':main()
