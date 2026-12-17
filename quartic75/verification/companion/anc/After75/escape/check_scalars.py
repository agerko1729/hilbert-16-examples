"""Check the constants of barrier.tex using rational arithmetic."""
from pathlib import Path
import sys,json,hashlib
from fractions import Fraction as F
if not __debug__:raise RuntimeError("Use assertions.")
root=Path(__file__).resolve().parents[2]/"Paper75"/"arxiv"/"anc"
blob=(root/"coefficients.json").read_bytes().replace(b'\r\n',b'\n').replace(b'\n',b'\r\n')
assert hashlib.sha256(blob).hexdigest()=="03fc939d94dda083a793f327e14f0083d85da8abf5c72116df6ea37075f3d19c"
sys.path.insert(0,str(root))
import plane
plane.check()
inp=json.loads(blob)
p,q,d,m=[F(inp["geometry"][i])for i in ("p","q","d","m")]
assert inp["epsilon_power"] < -30
eps=F(1,10**30)
assert p>F("1.025") and q<13 and d<F(".26") and m>700
assert d*d*q<F(".94")**2
shift=2*10**16
assert p-1-eps*shift>F(".02") and q+eps*shift<14
assert eps*shift*(1+d)<F(".12")
assert (1+d)*(900+10**18*eps)+18*eps<2000
assert 2*(1-d)*F(".02")-2000*eps>F(".02")
# Bounds on the boundary shell.
M=F("1.001")
assert F(".02")>F(1,2)**700
assert 1+2*10**9*eps<M*M
assert 14*M*M<15<2**700
assert 6*(1+M+M**3+M**5)<30
assert F(".02")*4*10**8>30 and 2*10**9*eps*15+30*eps<1
assert 2*q*M+eps*shift<30
qterm=(2*10**9*eps)*30/(m*F(".02"))
assert 2*(2*M+qterm)<5 and qterm<F(1,2)
assert (900+eps*(10**18+6))*M**4<1000
assert 1000+4*1000*5/F(".02") < 10**8
print("All fixed-input and shell inequalities for barrier.tex passed.")
