"""Write Lean residual checks for the seven peaks of the two exterior families."""
import json
from pathlib import Path
from argparse import ArgumentParser

root=Path(__file__).resolve().parent
batch=4

def literal_poly(p):
    e=min((a&(-a)).bit_length()-1 for a in p if a)
    assert all(a%2**e==0 for a in p)
    return "scale (2^"+str(e)+")\n    ["+",\n     ".join(str(a//2**e)for a in p)+"]"

def reduce_prim(p,m):
    # The coarser grid shrinks the source. Lean must still verify the
    # residual and recompute the new integral at precisely this scale.
    e=1200-(10*m//3+68)
    return [((a+2**(e-1))//2**e)*2**e for a in p]

def combine(t):
    if len(t)==1:return t[0]
    k=len(t)//2
    return f'(join {combine(t[:k])} {combine(t[k:])})'

def run(i,side,d):
    tag=f'{i}{side}'
    sign=1 if (i+side)%2 else -1
    mag=[66,66,66,66,75,88,126][i]
    m=d['digits']
    header=f"""
namespace PKChord.Cert.P{tag}
open MidChord.Poly MidChord.Poly.Model
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option autoImplicit false
set_option Elab.async false

"""
    def emit(name,imports,body,title):
        s=''.join('import '+k+'\n' for k in imports)+'\n/-! # '+title+' -/\n'+header+body+'\nend PKChord.Cert.P'+tag+'\n'
        path=root/(name+'.lean')
        if not path.exists() or path.read_text('utf8')!=s:path.write_text(s,encoding='utf8',newline='\n')
        return name
    full = 'true' if i==0 else 'false'
    wall=reduce_prim(d['wall'],m)
    content=f"""private def wallPrim : P := {literal_poly(wall)}

def wd : LateChord.Cert.WallData := ⟨l0, r0, {d['c']}, wallPrim⟩

theorem wall : wd.Valid {m} := by constructor <;> decide +kernel
"""
    deps=[emit('PKBatch'+tag+'W',['PKProbeData','LLWallModel'],content,"Wall polynomial at probe "+tag)]
    pts={0:"0",2**1200:"S", d['sr']:"sr0",d['sl']:"sl0",
         sum(d["arcs"][0][-1]["j"]):"jr0",sum(d["arcs"][1][-1]["j"]):"jl0",sum(d["arcs"][2][-1]["j"]):"j10"}
    prev=0
    prevj=2**1200
    final=''
    for groupno,arc in enumerate(d['arcs']):
        flag = ['true',full,'true'][groupno]
        kind = ['first','middle','last'][groupno]
        code='ABC'[groupno]
        tot=0
        groups=[]
        for idx in range(0,len(arc),batch):
            body=''
            group=code+str(idx//batch)
            items=[]
            rows=arc[idx:idx+batch]
            sub=0
            l,jl=prev,prevj
            for k,p in enumerate(rows,idx):
                name=code.lower()+str(k)
                pol=[p[j] for j in ['j','v','w']]+[reduce_prim(p['f'],m)]
                s=2*sum(pol[-1][1::2])
                sub+=s
                names=[a+name for a in ['jp','vp','wp','fp']]
                for t,v in zip(names,pol):
                    body+=f'private def {t} : P := {literal_poly(v)}\n\n'
                r,jr=p['h'],sum(p['j'])
                keys=[pts.get(u,str(u)) for u in [prev,r,prevj,jr]]
                body+=f'def panel{name} : ArcData :=\n  ⟨'+',\n   '.join(keys+names)+'⟩\n\n'
                body+=f"""private theorem ok{name} : panel{name}.Valid b0 a0 {m} {flag} := by
  constructor <;> decide +kernel

private def total{name} : ℤ := {s}

private theorem calc{name} : WideChord.Check.integral panel{name}.prim = total{name} :=
  by decide +kernel

"""
                items.append(f'(ok{name}.one ht calc{name})')
                prev,prevj=r,jr
            left,right,ji,jf=[pts.get(u,str(u))for u in [l,r,jl,jr]]
            body+=f"""def subtotal{group} : ℤ := {sub}

theorem checked{group} : Sum b0 a0 {m} {flag} {len(rows)}
    {left} {right}
    {ji} {jf} subtotal{group} := by
  have h := {combine(items)}
  exact h.replace (by decide +kernel)
"""
            deps.append(emit('PKBatch'+tag+group,['PKCollect','PKProbeData'],body,'Arc polynomials at probe '+tag+', group '+group))
            groups.append('checked'+group)
            tot+=sub
        ends=["0 sr0 S jr0","sr0 sl0 jr0 jl0","sl0 S jl0 j10"][groupno]
        final+=f"""def {kind}Tot : ℤ := {tot}

theorem {kind}Sum : Sum b0 a0 {m} {flag} {len(arc)} {ends} {kind}Tot := by
  have h := {combine(groups)}
  exact h.replace (by decide +kernel)

"""
    n,u,k=map(len,d["arcs"])
    final+=f"""theorem net : 0 < score {full} b0 wd jr0 jl0 firstTot middleTot lastTot ({sign}) {mag} :=
  by decide +kernel
"""
    emit('PKNet'+tag,['PKTotalBase']+deps,final,"Signed integer bound at probe "+tag)
    body=f"""theorem evidence : Evidence := by
  exact checked (wd:=wd) (i:={sign}) (mag:={mag}) probe (fun _ => wall)
    firstSum middleSum lastSum (by decide) (by norm_num) (by decide) net
"""
    emit('PKResult'+tag,['PKTotal','PKEvidence','PKNet'+tag],body,"Signed bound at probe "+tag)
    print(tag,n+u+k,"arc panels")
if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument("windows",nargs="*",type=int)
    for i in p.parse_args().windows or range(0,7):
        for side,d in enumerate(json.loads((root/f"peak{i}.json").read_text())):
            run(i,side,d)
