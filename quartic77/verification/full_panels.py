"""Recompute the whole-oval residuals from the proposal literals in Lean.

This optional cross-check uses fmpz_poly, with ordinary integer lists in
place of the Kronecker encodings used by the Lean proof. It does not
derive the analytic error bounds. No trajectory integrator is needed.
"""
from pathlib import Path
from types import SimpleNamespace
import re, sys

home = Path(__file__).resolve().parents[1]
proposals = home/"formal/lean/Quartic77/Full"
sys.path.insert(0,str(home.parent/"quartic75/development/Full75"))
import score, residual_check as ar

def source(name):
    return (proposals/(name+".lean")).read_text(encoding="utf-8")

def decode(n):
    return n//2 if n%2==0 else -(n+1)//2

def load():
    grid = []
    models = {}
    for i in ("", "0","1","2","3","4","5"):
        s = source("FOTab"+(i or "Label"))
        if i:
            a,b = (int(re.search(r"def "+k+r" : ℤ := (-?\d+)",s)[1]) for k in ("lo","hi"))
            if not grid:grid.append(a)
            assert a==grid[-1] and a<b
            grid.append(b)
        rows={}
        for name,r in re.findall(r"private def (\w+) : MidChord.Poly.P :=\s*full_row%\[([^\]]*)\]",s):
            rows[name]=[decode(int(x.strip(),16))for x in r.split(",")] if r.strip() else []
        for name,terms in re.findall(r"def (\w+) : Level.Rows := \[([^\]]*)\]",s):
            name={"ρ":"rho","β":"beta","L":"lam"}.get(name,name)
            models[name+i]=[rows.pop(k)for k in terms.split(",")]
        assert not rows
    assert grid[0]==-128 and grid[-1]==128 and len(models)==22
    return dict(grid=grid,models=models,bits=2240)

def bounds(self):
    c=list(map(int,self.p.coeffs()))
    bits=max((u.bit_length()for u in c),default=0)
    ok=(4*self.mass<ar.B and ((self.n<<182)+self.err)*10**610<=ar.S
        and all(-(1<<181)<=z<1<<181 for z in c))
    return ok,bits,self.err.bit_length()

def main():
    if not __debug__:raise RuntimeError("Assertions are required")
    data=load()
    if len(sys.argv)==2:
        if score.read(sys.argv[1])!=data:
            raise ValueError("Proposal file differs from the Lean literals")
        print("Proposal data match the seven coefficient tables in Lean.")
        return
    if len(sys.argv)>2:raise SystemExit("Usage: full_panels.py [path-to-proposal]")
    for k,vec in zip(("pCoeffs","vCoeffs"),score.polynomials(data)):
        entries=re.search(r"def "+k+r" : List ℤ := \[([^\]]*)\]",source("FOValues"))[1]
        assert vec==[int(x.strip(),16)for x in entries.split(",")]
    fields=re.findall(r"def (\w+) : ℤ :=\s*(-?\d+)",source("FOFieldData"))
    assert len(fields)==30
    c=SimpleNamespace(**{k:ar.Model.literal(int(v),1) for k,v in fields})
    # Keep the 75-example's integer arithmetic, with the cap and acceptance
    # test of this example. Check every polynomial coefficient individually.
    ar.CAP=1746
    ar.Model.check=bounds
    for i in range(6):
        peaks={}
        for n in range(24):
            for k,(ok,bits,err) in ar.checks(c,data,i,n).items():
                if not ok:raise ValueError((i,n,k,bits,err))
                peaks[k]=max(peaks.get(k,0),bits)
        print(f"Panel {i}, maximum coefficient bits {peaks}",flush=True)
    print("Six panels and all 24 sample levels passed. Both period polynomials matched.")
    print(f"Longest product after rounding used {ar.Model.long} terms.")

if __name__=="__main__":main()
