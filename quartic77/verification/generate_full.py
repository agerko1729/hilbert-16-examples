"""Regenerate the proposed angular polynomial data for the whole ovals.

Compare every coefficient with the Lean project using --check.
Use --out FILE to save a separate copy. The numerical midpoints
are only proposals for the kernel checks.
"""
import argparse, shutil, sys
from pathlib import Path
from tempfile import TemporaryDirectory
here=Path(__file__).resolve().parent
root=here.parents[1]
sys.path[:0]=[str(root/'quartic77/verification'),str(root/'quartic75/development/Full75'),str(root/'quartic75/verification/main/anc')]
from params import parameters
from raw77 import raw
import candidate
import projective
from flint import arb as R

class NewLevel(projective.Level):
    def __init__(self,z):
        geom,xi,om,y=parameters()
        _,_,_,self.d,self.c,self.e,self.p,self.q,_,_=geom
        self.m=R(2789)
        y1,y2,y3,y4,self.uu,self.uw,self.gamma=raw(geom,self.m,om,y)
        self.rc=[-y2-y3,y3,-y1]
        self.sc=[y2+y3+y4,-y3,y1]
        self.omega=om
        self.a=R("5e-17")
        self.Z=R(z)
        self.S=-R("3067635.0270689831746254368049812474268")*R("1e-320")
        u=self.c*xi+self.e*self.d
        w=self.e*xi-self.c*self.d
        self.U=u; self.W=w
        a=1-u*u-w*w;b=1-self.p*u*u-self.q*w*w
        self.F=a.log()+b.log()/self.m+(self.a*(1+self.Z))**2
        self.cheb=R(1)
        for i in range(20):self.cheb*=(self.Z+1)/2-R(i+1)/21

def main():
    if not __debug__:
        raise RuntimeError("Assertions are required")
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check",action="store_true")
    mode.add_argument("--out",type=Path)
    args=parser.parse_args()
    if args.out and args.out.exists():
        parser.error("Choose a new output file")
    with TemporaryDirectory() as folder:
        path=Path(folder)/"candidate.json.gz"
        candidate.Level=NewLevel
        sys.argv[1:]=["--out",str(path),"--degree","1728","--nodes","22"]
        candidate.main()
        if args.check:
            import full_panels
            sys.argv[1:]=[str(path)]
            full_panels.main()
        else:
            with path.open("rb") as src,args.out.open("xb") as dst:
                shutil.copyfileobj(src,dst)

if __name__=='__main__':main()
