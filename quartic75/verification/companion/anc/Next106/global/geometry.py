"""Bounds on the two stationary radii, wall contacts and box derivatives."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"After75"/"negative"))
from peaks import get,density,arb
def main():
    if not __debug__:raise RuntimeError("Run the checks with assertions enabled")
    g=get()
    p,q,c,e,d,m=[g[k]for k in ('p','q','c','s','d','m')]
    assert 1<p<arb('1.1') and 12<q<13 and 700<m<800
    err=arb(0,'1e-12')
    v=d+err
    xo=(1-v*v).sqrt()
    A=p*c*c+q*e*e
    B=(p-q)*c*e*v
    C=(p*e*e+q*c*c)*v*v-1
    z=(B*B-A*C).sqrt()
    a,b=(-B-z)/A,(-B+z)/A
    assert -xo<a<0<b<xo
    assert e*a-c*v < -arb('.01') and e*b-c*v>arb('.01')
    assert -xo+arb('1e-8')<g['tm']<a-arb('1e-8')
    assert b+arb('1e-8')<g['tp']<xo-arb('1e-8')
    def grad(u,w):
        Q,R=1-u*u-w*w,p*u*u+q*w*w-1
        assert min(Q,R)>arb('1e-6')
        return 2*u*(p/(m*R)-1/Q),2*w*(q/(m*R)-1/Q)
    def gap(u,w):
        Q,R,L,N=density(g,u,w)
        # R is K from density(), and negative.
        D=N/(Q*R)**2
        assert abs(D)>arb('1e-5')
        return D
    levels=[]
    for k,sgn in [('tp',1),('tm',-1)]:
        x=g[k]
        u,w=g['U'](x),g['W'](x)
        Q,R=1-u*u-w*w,p*u*u+q*w*w-1
        h=Q.log()+R.log()/m
        levels.append(h)
        fu,fw=grad(u+err,w+err)
        n=-e*fu+c*fw
        assert arb('.01')<sgn*n<100
        assert sgn*w>arb(".05")
        D=gap(u+err,w+err)
        print("wall",sgn,"f",h.str(10),"normal",n.str(5),"density",D.str(5))
    for j in range(2):
        v=(p,q)[j]
        r=(1-m*(1-1/v)/(m+1)).sqrt()
        h=(1-r*r).log()+(v*r*r-1).log()/m
        levels.insert(0,h)if not j else levels.append(h)
        for s in (-1,1):
            u,w=(err, s*r+err)if j else (s*r+err,err)
            Q,R,L=1-u*u-w*w,p*u*u+q*w*w-1,d+c*w-e*u
            assert min(Q,R)>arb('1e-6')
            assert (s if j else -s)*L>arb('.001')
            fu=2*(p/(m*R)-1/Q)-4*u*u*(1/Q**2+p*p/(m*R**2))
            fw=2*(q/(m*R)-1/Q)-4*w*w*(1/Q**2+q*q/(m*R**2))
            cross=-4*u*w*(1/Q**2+p*q/(m*R**2))
            assert fu<-1 and abs(cross)<arb('.001') and abs(fu)<10**8 and abs(fw)<10**8
            if j:
                assert fw<-1
                D=gap(u,w)
                print('peak',s,'density',D.str(5))
            else:assert fw>1
    assert all(x+arb('.0001')<y for x,y in zip(levels,levels[1:]))
    print("Ordered stationary heights and box Hessians passed.")
if __name__=='__main__':main()
