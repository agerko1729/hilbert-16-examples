"""Produce or verify the exact two polynomial components by degree in epsilon."""
from pathlib import Path
import sys,hashlib
sys.path.insert(0,str(Path(__file__).resolve().parent))
from flint import fmpq, fmpq_mpoly_ctx
from inputs import inputs, rational, here
import regular

def field():
    """Return a pair of dictionaries (i,j,l) -> rational, for X^i Z^j eps^l."""
    p,q,d,c,e,m,a,data=inputs()
    Y=list(map(rational,data["Y"]))
    assert data["epsilon_power"]==-50000000
    assert len(a)==11 and len(Y)==7
    gamma=Y[6]
    assert 0<gamma<1 and 1<p<q<13 and fmpq(1,4)<d<fmpq(26,100)
    assert max(map(abs,a))<6 and max(map(abs,Y))<5
    regular.check(p,q,m,a)
    u,v,r,s=regular.regular(p,q,m,a,Y[:6])
    assert max(abs(i) for i in [u,v]+r+s)<10**16
    x,L,k=fmpq_mpoly_ctx.get(('x','L','k')).gens()
    U,W=c*x-e*(L-d),e*x+c*(L-d)
    Q=1-U**2-W**2
    K=1-p*U**2-q*W**2
    Ks=K+k*(u*U+v*W)
    A1=a[0]+a[1]*Q+a[2]*Q**2
    A2=a[3]+a[4]*Q+a[5]*Q**2
    T=a[7]+a[8]*x+a[9]*x**3+a[10]*x**5
    b=-a[10]*x**4
    R=W*(r[0]+r[1]*Q+r[2]*K)
    S=U*(s[0]+s[1]*Q+s[2]*K)
    def alpha(i):
        du,dw=U.derivative(i),W.derivative(i)
        dq=Q.derivative(i)
        om=A1*dw-A2*du-Q*(a[2]*W-a[5]*U)*dq*fmpq(1,2)-a[6]*K.derivative(i)
        om+=k*(R*du+S*dw+(b if i==0 else 0))
        return Ks*dq+(1/m)*Q*Ks.derivative(i)-gamma*k*om
    ax,al=alpha(0),alpha(1)
    P=-x*ax-L*al-k*(Q*Ks-gamma*k*T)
    H=-ax
    def swap(F):
        a=F.to_dict()
        assert all(i+j<=4 and 0<=l<=2 for i,j,l in a)
        return {(int(i),int(4-i-j),int(l)):v for (i,j,l),v in a.items()}
    out=(swap(P),swap(H))
    assert max(abs(value)for F in out for value in F.values())<10**22
    # At least one degree-four term cannot vanish under this substitution.
    assert any(i+j==4 and l==0 and abs(value)>1
               for F in out for (i,j,l),value in F.items())
    return out

def table():
    F=field()
    rows=["# Exact coefficient table for a rational planar quartic",
          "# epsilon = 10^(-50000000)",
          "# Each row gives the contribution (a0 + a1*epsilon + a2*epsilon^2)*X^i*Z^j.",
          "component i j a0 a1 a2"]
    for tag,component in zip(("dX/dt","dZ/dt"),F):
        for n in range(5):
            for i in range(n,-1,-1):
                parts=(component.get((i,n-i,k),0) for k in range(3))
                rows.append(" ".join(map(str,(tag,i,n-i,*parts))))
    return ("\n".join(rows)+"\n").encode('ascii')

def check(write=False):
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    path=here/'monomials.txt'
    data=table()
    if write:
        path.write_bytes(data)
    assert data==path.read_bytes().replace(b'\r\n',b'\n')
    print('Total degree four. Checked 30 rational coefficients and six identities.',flush=True)
    print('Monomial table SHA-256',hashlib.sha256(data).hexdigest(),flush=True)

if __name__=='__main__':
    check(sys.argv[1:]==['--write'])
