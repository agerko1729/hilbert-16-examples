"""Exterior integrals. See the sign derivation in lowcheck.tex."""
from flint import arb, acb, arb_poly, ctx
def root(f,a,b):
    a=arb(a).lower();b=arb(b).upper()
    if f(a)<0<f(b):
        sign=1
    else:
        assert f(b)<0<f(a)
        sign=-1
    for _ in range(125):
        x=((a+b)/2).mid()
        y=f(x)*sign
        if y>0:
            b=x
        elif y<0:
            a=x
        else:
            h=arb("1e-29")
            assert f(x-h)*sign<0 and f(x+h)*sign>0
            return x+arb(0,h)
    return a.union(b)


def integral(f,a,b,tol="1e-16"):
    return acb.integral(f,a,b,abs_tol=arb(tol),rel_tol=arb(tol)).real


def model(geom, m, x, X):
    L,A,V,d,c,s,p,q,xp,xm=geom
    a1,b1,f1,a2,b2,f2,G,t0,t1,t3,t5=x
    z=arb_poly([0,1])
    Q,K=V-z*z,1-p*(c*z+s*d)**2-q*(s*z-c*d)**2
    U,W=c*z+s*d,s*z-c*d
    A1,A2=arb_poly(x[:3]),arb_poly(x[3:6])
    E1,E2=[(m-1)*u+z*u.derivative()+z*z*(u[2]/2)for u in (A1,A2)]
    T=arb_poly([t0,t1,0,t3,0,t5])
    delta=q-p
    nu=1/m
    Yp,Ym=Q(xp),Q(xm)
    P=s*A1(Q)-c*A2(Q)-Q*(W*f1-U*f2)*Q.derivative()*arb(".5")-G*K.derivative()
    num=(P-nu*T.derivative())*Q-(1-nu)*T*Q.derivative()
    h0=q*A/m
    saddle=(p*L/(m+1))**nu*m*L/(m+1)
    cent=(m/(m+1))**(m+1)
    xr=V.sqrt()
    rr=Q.derivative()*K+nu*Q*K.derivative()
    tm=root(rr,-xr,xm);tp=root(rr,xp,xr)
    mxpos=(Q(X)/A)**m*K(X)/h0
    cutneg=-(Q(tm)/A)**m*K(tm)/h0
    cutplus=Q(tp)*(-K(tp))**nu
    def residues(x):
        z0=(2*x)**2*K(x)
        z1=z0*(1/x+K.derivative()(x)/K(x))
        b=num(x)/z0
        return x,b,(num.derivative()(x)-b*z1)/z0
    RR=[residues(j*xr)for j in (1,-1)]
    RR.extend((u,arb(0),num(u)/(Q(u)**2*K.derivative()(u)))for u in (xp,xm))
    wconst=num[6]/K[2]
    def F(x,logdist=None,j=None):
        ans=wconst*x
        for k,(u,b,g)in enumerate(RR):
            if k==j:
                ans+=g*logdist
            else:
                ans+=g*abs(x-u).log()-b/(x-u)
        return ans
    def H(x,logdist=None,j=None):
        return m*G/Q(x)+F(x,logdist,j)
    Bnum=W*A1(Q)-U*A2(Q)-nu*T
    def B(x):
        return Bnum(x)/Q(x)

    def close(t,j):
        """Wall root box and (x_h-x_j)/(h/Y_j^m)."""
        x=RR[j][0]
        Y=Q(x)
        tol=arb("1e-60")
        u=arb(0,tol)
        y=x+u
        a=1/((Q(y)/Y)**m*(K.derivative()(x)+K[2]*u))
        assert (t/Y)**m<arb("1e-65") and abs(a)<2
        return y,a,m*(t/Y).log()+abs(a).log()

    def low(t):
        assert 0<t<saddle and (t/(L-arb("1e-60")))**m<arb("1e-66")
        plus,_,wplus=close(t,2)
        minus,_,wminus=close(t,3)
        lim=arb(0,"1e-60")
        def angle(x,inner):
            u,w=U(x),W(x)
            if inner:u,w=p.sqrt()*u,q.sqrt()*w
            return arb.atan2(w,u)
        def encl(fn,a,b):
            n=2048
            h=(b-a)/n
            one=arb("0.5 +/- 0.5")
            return h*sum(fn(a+(j+one)*h)for j in range(n))
        def bulk(th):
            si,cs=th.sin_cos()
            u,w=cs*((1-lim)/p).sqrt(),si*((1-lim)/q).sqrt()
            Y=L+(A-L)*si*si
            z=Y+(1-Y)*lim
            b=u*E1(z)+w*E2(z)+2*(m-1)*G*delta*u*w
            return b/((p*q).sqrt()*z*(z+m*(1-Y)*lim))
        def edge(x):
            return num(x)/(Q(x)*(Q(x)*K.derivative()(x)+m*K(x)*Q.derivative()(x)))
        both=(encl(bulk,angle(plus,True),angle(minus,True)+2*arb.pi())
              +edge(minus)-edge(plus)+F(plus,wplus,2)-F(minus,wminus,3))
        outer=lambda u:Q(u)*(-K(u))**nu-t
        xm1=root(outer,-xr,tm)
        xp1=root(outer,tp,xr)
        def ring(th):
            si,cs=th.sin_cos()
            k=p+delta*si*si
            kp=2*delta*si*cs
            z=t*arb(1,".01")
            for j in range(5):
                nxt=t/(k*(1-z)-1)**nu
                if not j:assert z.contains_interior(nxt)
                z=nxt
            r=k*(1-z)-1
            assert r-nu*k*z>0
            zp=-nu*z*(1-z)*kp/(r-nu*k*z)
            rho=(1-z).sqrt()
            dr=-zp/(2*rho)
            u,w=cs*rho,si*rho
            up,wp=cs*dr-w,si*dr+u
            a=wp*A1(z)-up*A2(z)-zp*z*(f1*w-f2*u)/2+G*(kp*(1-z)-k*zp)
            return a/(r*z)
        end=lambda x:F(x)+nu*T(x)/(Q(x)*K(x))
        extra=encl(ring,angle(xp1,False),angle(xm1,False)+2*arb.pi())
        return both,both+extra+end(xm1)-end(xp1)

    def conic():
        def kernel(theta,analytic):
            u,w=theta.cos(),theta.sin()
            r=p*u*u+q*w*w-1
            return (a1*u+a2*w+2*delta*G*u*w)*r.pow(nu-1,analytic=analytic)
        end=lambda x:T(x)*(-K(x))**(nu-1)
        h,j=s.asin(),d.asin()
        return integral(kernel,h-j,h+j+arb.pi())+end(xr)-end(-xr)

    def middle(t,i):
        """Subtract the calibrated reference before division by t^m."""
        assert saddle<t<Ym and (t/Ym)**m<arb("1e-65")
        C=lambda z:i*(t/z)**m
        Eu=lambda z:q*(A-z)+C(z)
        Ew=lambda z:p*(z-L)-C(z)
        z0=arb(".005")
        bound=arb(0,"1e-140")
        u0=root(Eu,L,t*arb("1.03"))if i<0 else z0
        w0=root(Ew,L,t*arb("1.03"))if i>0 else z0
        def fun(isu,kind):
            E=E2 if isu else E1
            e=i if isu else -i
            def fn(u,analytic):
                a=q*(A-u) if isu else p*(u-L)
                v=(u/t).pow(m,analytic=analytic)
                if kind==0:
                    mass=v*a.sqrt(analytic=analytic)
                elif kind==1:
                    mass=v*(a+e/v).sqrt(analytic=analytic)
                else:
                    mass=e/(a.sqrt(analytic=analytic)+(a+e/v).sqrt(analytic=analytic))
                return mass*E(u)/(u*u*delta.sqrt())
            return fn
        def raw(isu,kind,b):
            a=(z0 if isu else L) if kind==0 else (u0 if isu else w0)
            return integral(fun(isu,kind),a,b)+bound
        def diff(isu,b):
            limit=u0 if isu else w0
            adh=(i>0)==isu
            k=t*arb(".98") if adh else limit
            assert L<k<b
            out=integral(fun(isu,2),k,b)-raw(isu,0,k)
            if adh:out+=raw(isu,1,k)
            return out
        def extra():
            # Derivative of twice the integral from Y_- to the moving crest.
            r=A+arb(0,"1e-61")
            def kernel(v,analytic):
                z=r-(r-Ym)*v*v
                return E2(z)/(z*z)
            return (2*i*((r-Ym)/(q*delta)).sqrt()*integral(kernel,0,1)
                    +arb(0,"1e-50"))
        def endpoint(j):
            y,a,b=close(t,j)
            sgn=1 if j==2 else -1
            assert U(y)*sgn>0 and W(y)*sgn>0
            z=Q(y)
            Y=Q(RR[j][0])
            dq=Q.derivative()(y)
            dB=Bnum.derivative()(y)/z+(m-1)*dq*B(y)/z
            dS=sgn*dq*((Eu(z)/delta).sqrt()*E2(z)-(Ew(z)/delta).sqrt()*E1(z))/(z*z)
            value=i*a*(z/Y)**m*(dB+dS)
            value+=diff(True,Y)-sgn*diff(False,Y)
            if j==3:value+=extra()
            return value,H(y,b,j)
        am,fm=endpoint(3)
        common=-i*am+fm
        if i>0 and t<Yp:
            ap,fp=endpoint(2)
            return common+ap-fp
        wall=lambda x:(Q(x)/t)**m*K(x)-i
        b=root(wall,X,xp)if i>0 else root(wall,-xr+arb("1e-5"),tm)
        z=Q(b)
        assert i*U(b)>0 and not W(b).contains(0)
        psi=(Yp/t)**m*B(xp)+raw(True,0,Yp)-raw(False,0,Yp)
        return (common+i*((z/t)**m*B(b)-psi)-H(b)+raw(True,1,z)
                -(1 if i*W(b)>0 else -1)*raw(False,1,z))

    def late(logamp,i):
        amp=arb(logamp).exp()
        rel=h0*amp
        crit=A*m/(m+1)
        Eu=lambda u:q*(A-u)+i*rel*(A/u)**m
        Ew=lambda u:p*(u-L)-i*rel*(A/u)**m
        assert saddle<cutplus<A*rel**nu
        if i>0:
            assert amp<mxpos
            lo,hi=root(Ew,L,1),root(Eu,A,1)
        else:
            assert amp<cent
            lo,hi=root(Eu,L,crit),root(Eu,crit,A)
        def arc(isu,a,b):
            if isu:
                e,E=q,E2
            else:
                e,E=p,E1
            def kernel(u,analytic):
                v=(u/A).pow(m,analytic=analytic)
                u2=e*(A-u)+i*rel/v if isu else e*(u-L)-i*rel/v
                return v*E(u)*u2.sqrt(analytic=analytic)/(u*u)
            return integral(kernel,a,b,"1e-26")/(rel*delta.sqrt())
        uu=lambda a,b:arc(True,a,b)
        ww=lambda a,b:arc(False,a,b)
        full=2*uu(lo,hi) if i<0 else arb(0)
        if i<0 and amp>cutneg:
            return full,full
        wall=lambda u:(Q(u)/A)**m*K(u)-i*rel
        if i>0:
            a,b=root(wall,xm,X),root(wall,X,xp)
        else:
            assert amp<cutneg
            a,b=root(wall,-xr+arb("1e-7"),tm),root(wall,tm,xm)
        y,z=Q(a),Q(b)
        assert W(a)<0 and W(b)<0
        w=ww(y,z)
        if i>0:
            assert U(b)>0 and not U(a).contains(0)
            u=(1 if U(a)>0 else -1)*uu(y,hi)-uu(z,hi)
        else:
            assert U(a)<0 and U(b)<0
            u=full-uu(y,z)
        return (u+w+((z/A)**m*B(b)-(y/A)**m*B(a))/rel+i*(H(a)-H(b)),full)
    return locals()
