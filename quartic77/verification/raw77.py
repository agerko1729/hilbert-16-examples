"""Supplementary cross-check using all four quadrants and unnormalized columns.

This optional check tests the change to the original field coefficients
at the decimal seed. It is not used in the contraction proof. Based on
the full-oval calculation for quartic75.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from flint import acb,arb,acb_series,ctx
from integral20 import profile,primitive
from cert20 import seed
from form20 import cap

def raw(geom,m,omega,normalized):
    """Apply the linear change of controls in Section 4.3."""
    y=normalized[:]
    for j in range(2):
        t=m*geom[j]/(m+1)
        k=geom[6+j]
        a,b,c=omega[3*j:3*j+3]
        C1=(m+arb("1.5"))*c/(k*(m+1))
        C0=m*b/(k*(m+1))+C1*t
        E=(m-1)*a+m*b*t+(m+arb("1.5"))*c*t*t
        Y=(m-1)*normalized[4+j]/E
        y[4+j]=Y
        y[1]+=Y*(C1/2+(m/2-j)*C0/(m-1))
        y[2]-=Y*C1/2
        y[3]+=Y*(2*j-1)*C0/(m-1)
    return y
def columns(g, a, nu, f, n=3584):
    """Enclose the eight columns through degree ten in f-f_tangent."""
    depth = 11
    ctx.cap = depth+1
    _, _, _, d, c, e, p, q, _, _ = g
    step = 2*arb.pi()/n
    data = [acb_series([0]) for _ in range(8)]
    block = []
    for i in range(n):
        t = acb(i*step, arb('.19'))
        X, Y = t.cos(), t.sin()
        J, Jt = p*X*X + q*Y*Y, 2*(q-p)*X*Y
        z = profile(J, f, nu, depth)
        Q, K = 1-z, 1-z*J
        zt = -nu*z*Jt/(nu*J+K/Q)
        U, W = z.sqrt()*X, z.sqrt()*Y
        Ut, Wt = -W+U*zt/(2*z), U+W*zt/(2*z)
        Kt = -zt*J-z*Jt
        x, y, yt = c*U+e*W, c*W-e*U, c*Wt-e*Ut
        A1 = a[0] + a[1]*Q + a[2]*Q**2
        A2 = a[3] + a[4]*Q + a[5]*Q**2
        A0 = Q*(a[2]*W-a[5]*U)/2
        T = a[7] + a[8]*x + a[9]*x**3 + a[10]*x**5
        den = Q*K
        angle = (A1*Wt - A2*Ut + A0*zt - a[6]*Kt)/den
        mass = (A1*W.derivative() - A2*U.derivative()
                + A0*z.derivative() - a[6]*K.derivative())/den
        for j, val in enumerate((z/Q, z/den, z*z/den, U*Wt/den)):
            data[j] += val
        for j,(P,Pt) in enumerate(((U,Ut),(W,Wt))):
            data[j+4] -= (angle+nu*angle.derivative())*P/K
            data[j+4] -= nu*mass*(Pt-Kt*P/K)/K
        block.append((angle, mass, T/den, yt/(y+d)))
    Nf = [primitive([(j+1)*b[j+1] for b, _, _, _ in block])
          for j in range(depth)]
    for i, (angle, mass, tau, ell) in enumerate(block):
        diff = mass - acb_series([row[i] for row in Nf])
        data[6] += angle*diff
        data[7] -= ell*(diff-tau)

    decay = (-arb('.11')).exp()
    error = 100*n*arb('1e24')*decay**n/(1-decay)**2
    return [[(x[j]/n).real + arb(0, (error*200000**j).upper())
             for x in data] for j in range(depth)]



def check():
    if not __debug__:raise RuntimeError('Assertions required')
    data=seed()
    _,g,f,w,_=cap(data['v'])
    m=data['v'][3]
    y=raw(g,m,w,data['y'])
    print('Reference raw controls', ', '.join(q.str(12,radius=False)for q in y), flush=True)
    with ctx.workprec(512):
        A=columns(g,w,1/m,f)
        D=[sum(a*b for a,b in zip(row,y+[1])) for row in A]
        print("Raw maximum residual through D9", max(abs(r).upper()for r in D[:10]).str(5))
        print("Raw D10",D[10].str(10))
        assert all(abs(u)<arb('1e-60') for u in D[:10]) and 3067190<D[10]<3067191
    print("Optional direct calculation agrees.")
if __name__=='__main__':check()
