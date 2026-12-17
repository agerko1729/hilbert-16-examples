"""Evaluate the normalized ellipse reference by a three-term integer recurrence.

Arb supplies the input intervals and an initial coefficient on each panel.
The check uses the ODE, decreasing from 1 on the U moment to r and from r
to L/A on the W moment. It needs no assumed accuracy of those initial
coefficient proposals and no incomplete beta or gamma functions.
"""
from pathlib import Path
from time import monotonic
from argparse import ArgumentParser
import sys

from flint import arb, fmpz, ctx

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'Paper75' / 'arxiv' / 'anc'))
from inputs import inputs
from calibration import geometry


def literal(x):
    if x < 0:
        return '-' + literal(-x)
    return '0x' + fmpz(x).str(base=16)


class Trace:
    """Split kernel reduction into independent checks of moderate length."""
    def __init__(self, i, vals):
        self.name = 'Run%02d' % i
        path = Path(__file__).with_name('RC'+self.name+'.lean')
        self.file = path.open('w',encoding='utf-8')
        self.w('import RCData\n')
        self.w('namespace EllipseRef.'+self.name)
        self.w('set_option maxRecDepth 32768')
        self.w('set_option maxHeartbeats 40000000')
        self.w('set_option Elab.async false')
        self.w('def par : Params := ⟨'+',\n'.join(map(literal,vals))+'⟩')
        self.w('def s0 := par.first')
        self.w('theorem tr0 : Trace par s0 := Trace.initial par')
        self.n = 0

    def w(self,line):
        print(line,file=self.file)

    def chunk(self,n,*vals):
        prev = self.n
        self.w(f'def s{n} : State := ⟨{n},'+',\n'.join(map(literal,vals))+'⟩')
        self.w(f'theorem step{n} : par.run s{prev} {n-prev} = s{n} := by decide +kernel')
        self.w(f'theorem tr{n} : Trace par s{n} := tr{prev}.next step{n}')
        self.n = n

    def close(self):
        self.w(f'def st := s{self.n}')
        self.w(f'theorem computed : Trace par st := tr{self.n}')
        self.w('theorem passed : st.Accepted := by decide +kernel')
        self.w('end EllipseRef.'+self.name)
        self.file.close()


class Recurrence:
    def __init__(self, digits, chunk):
        self.bits = (digits+300)*3322//1000+1
        self.S = fmpz(1) << self.bits
        self.target = fmpz(10)**digits
        self.stop = self.S // (10**9*self.target)
        self.total = 0
        self.chunk = chunk
        self.num = 0
        if chunk:
            assert self.bits==54216

    def rounded(self,x, check=True):
        y = x*self.S
        k = (y.mid()+arb('.5')).floor().fmpz()
        if check:
            assert abs(y-k) <= 1
        return k

    def panel(self,alpha,C,R,t0,t1,init):
        # f=((C+(R-C)*t^2))^alpha, t = mid + step*s, -1<=s<=1
        # ((1+u*s+v*s^2)*f') - alpha*(u+2*v*s)*f = 0.
        mid,step=(t1+t0)/2,(t1-t0)/2
        A=R-C
        z=C+A*mid**2
        u=2*A*mid*step/z
        v=A*step**2/z
        assert abs(u)<2 and abs(v)<1
        U,V,X,Y=map(self.rounded,(u,v,u*alpha,v*(2*alpha+1)))
        prev=fmpz(0)
        cur=self.rounded(z**alpha,False)
        low=high=integ=fmpz(0)
        mm=abs(cur)
        if self.chunk:
            trace=Trace(self.num,(U,V,X,Y,cur))
            self.num+=1
        for n in range(1000000):
            high += cur
            if n%2==0:
                low += cur
                integ += cur//(n+1)
            else:
                low -= cur
            mm=max(mm,abs(cur))
            last=n>=1472 and abs(cur)+abs(prev) < self.stop
            if self.chunk and n and (n % self.chunk==0 or last):
                trace.chunk(n,prev,cur,low,high,integ,mm)
            if last:
                break
            prev,cur=cur,((X*cur+Y*prev)>>self.bits)//(n+1)
            X-=U
            Y-=V
        else:
            raise ArithmeticError('degree limit exceeded')
        # Residual bound, multiplied first by S^2 and then by 10^digits.
        # The first term accounts for rounding in the recurrence and in
        # the four coefficients. The second accounts for the two final
        # coefficients of the ODE residual.
        err=n**2*(2*self.S+2*mm) + (4*n+10000)*(abs(prev)+abs(cur))*self.S
        assert err*self.target < self.S**2
        if self.chunk:
            assert err + n**2*2*(2**400-1)*mm <= self.S*(2**1010)
            trace.close()
        tol=arb(1)/self.target
        # At every panel boundary use the actual previous enclosure.
        shift=abs(arb(low)/self.S-init).upper()
        assert shift < 10**5*tol
        total=shift+200*tol
        value=abs(step)*2*(arb(integ)/self.S+arb(0,total+(n+1)/arb(self.S)))
        end=arb(high)/self.S + arb(0,total)
        self.total+=n
        print(' t=%.6g..%.6g  degree %d'%(float(t0),float(t1),n),flush=True)
        return value,end

    def moment(self,alpha,C,R,breaks,init):
        assert arb('.01')<C<=1 and arb('.01')<R<=1 and 0<alpha<1000
        L=[arb(x)/32 for x in breaks]
        area=arb(0)
        for i in range(len(L)-1):
            assert (R-C)*(L[i+1]-L[i])<0
            value,init=self.panel(alpha,C,R,L[i],L[i+1],init)
            area+=value
        return area,init


def run(digits,chunk=0):
    start=monotonic()
    ctx.dps=digits+400
    rec=Recurrence(digits,chunk)
    *geo,m,om,_=inputs()
    L,A,V,d,c,e,p,q,xp,xm=geometry(*geo)
    m=arb(m)
    a0,a1,a2,a3,a4,a5,g,t0,t1,t3,t5=map(arb,om)
    kv=L/A

    def endpoint(x,left):
        print('Endpoint',float(x),flush=True)
        r=(V-x*x)/A
        uw,finish=rec.moment(m-1,arb(1),r,[0,32] if left else [0,16,26,30,32],arb(1))
        wu,_=rec.moment(m-1,kv,r,[32,16,8,4,0] if left else [32,13,0],finish)
        rm=r*finish
        h=(rm+2*m*uw)/(2*m+1)
        b=(rm+2*m*kv*wu)/(2*m+1)
        U,W=c*x+e*d,e*x-c*d
        T=t0+t1*x+t3*x**3+t5*x**5
        return U*(a3*uw+A*(a4+a5*A)*h)-W*(a0*wu+A*(a1+a2*L)*b)+finish*T/m

    result=endpoint(xp,False)-endpoint(xm,True)
    if digits>=16010:
        assert -arb('1.01e-16000')<result < -arb('0.99e-16000')
    else:
        assert abs(result)<arb(10)**(-min(digits-9,15999))
    print('Reference',result.str(8),'total degree',rec.total,
          'bits',rec.bits,'seconds %.2f'%(monotonic()-start),flush=True)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions are required')
    parser=ArgumentParser()
    parser.add_argument('digits',type=int,nargs='?',default=750)
    parser.add_argument('--chunk',type=int,default=0,help='emit Lean traces with this chunk size (use 16020 digits)')
    args=parser.parse_args()
    run(args.digits,args.chunk)
