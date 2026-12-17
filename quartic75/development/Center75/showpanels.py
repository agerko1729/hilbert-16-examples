"""Generate sources for one bound per panel of the two wide contour tests."""
from pathlib import Path
import json

d=json.loads(Path('wide.json').read_text())
shift=2**570
def pol(p):
    assert all(x%shift==0 for x in p)
    return "scale (2^570)\n    ["+",\n     ".join(str(x//shift)for x in p)+"]"
header="""
namespace WideChord.Check
open MidChord.Poly
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 40000000
set_option Elab.async false

"""
def file(key,s):
    path=Path(key+'.lean')
    if not path.is_file() or path.read_text('utf8')!=s:
        path.write_text(s,encoding="utf8",newline="\n")
s="import WCData\n"+header.replace("open MidChord.Poly\n","")
for i,(a,b,*_)in enumerate(d):
    s+=f"def a{i} : ℤ :=\n  {a}\n\ndef b{i} : ℤ :=\n  {b}\n\n"
file("WCPoints",s+"end WideChord.Check\n")

def render(i,data):
    a,b,wp,ap,ss=data
    known={a:f'a{i}',b:f'b{i}'}
    def pt(x):
        f,z=x
        return f"Pt.{f} ({known.get(z,z)})"
    blocks=[]
    for prefix,cases in [('Wall',wp),('Arc',ap)]:
        names=[]
        for j,case in enumerate(cases):
            name=f"{prefix[0]}{i}{j}"
            nk=4 if prefix=='Arc' else 2
            pols=case[nk:]
            num=sum(case[-1][1::2])*2
            # Interior wall panels are independent of the height.
            if i==1 and prefix=='Wall' and d[0][2][j]==case:
                names.append(f"W0{j}")
                continue
            names.append(name)
            src='import WCPoints\nimport '+('WCPacked' if prefix=='Arc' else 'WCVerifyBase')+'\n'
            src+=f"\n/-! # {prefix} panel {j+1} of {len(cases)} for the {'left' if i==0 else 'right'} test -/\n"
            src+=header
            for key,cs in zip(('k','u','w','prim')[-len(pols):],pols):
                src+=f"private def {key}{name} : P := {pol(cs)}\n\n"
            exprs=list(map(pt,case[:nk]))+[key+name for key in ('k','u','w','prim')[-len(pols):]]
            src+=f"def {name} : {prefix}Data :=\n  ⟨"+",\n   ".join(exprs)+"⟩\n\n"
            src+=f"theorem valid{name} : {prefix}Valid {name} "
            if prefix=='Arc':
                src+='where\n'
                for f in ['le','upos','wneg','ini','term','ode']:
                    src+=f'  {f} := by decide +kernel\n'
                for f,u in [('usq','U'),('wsq','W'),('r_res','R')]:
                    src+=f'  {f} := by rw [ArcData.{u}_eq]; decide +kernel\n'
                src+='\n'
            else:
                src+=':= by\n  constructor <;> decide +kernel\n\n'
            src+=f"def sum{name} : ℤ :=\n  {num}\n\n"
            src+=f"theorem check_sum{name} : integral {name}.prim = sum{name} := by decide +kernel\n"
            src+="\nend WideChord.Check\n"
            file("WCPanel"+name,src)
        blocks.append(names)
    return blocks
blocks=[render(i,t)for i,t in enumerate(d)]
Path("blocks.json").write_text(json.dumps(blocks))
print(blocks)
