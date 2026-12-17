"""Write Lean residual checks for the longest cut chord with a single U turn."""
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
    sign=1 if side else -1
    mag=160
    m=d['digits']
    header=f"""
namespace DeepChord.Cert.P{tag}
open MidChord.Poly MidChord.Poly.Model
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option autoImplicit false
set_option Elab.async false

"""
    def emit(name,imports,body,title):
        s=''.join('import '+k+'\n' for k in imports)+'\n/-! # '+title+' -/\n'+header+body+'\nend DeepChord.Cert.P'+tag+'\n'
        path=root/(name+'.lean')
        if not path.exists() or path.read_text('utf8')!=s:path.write_text(s,encoding='utf8',newline='\n')
        return name
    wall=reduce_prim(d['wall'],m)
    content=f"""open LateChord.Cert (WallData)

private def wallPrim : P := {literal_poly(wall)}

def wd : WallData := ⟨a0, b0, {d['c']}, wallPrim⟩

theorem wall : wd.Valid {m} where
  magnitude := by decide +kernel
  res := by rw [resW_eq]; decide +kernel
"""
    deps=[emit('DPBatch'+tag+'W',['DPProbeData','DPFastWall'],content,"Wall polynomial at probe "+tag)]
    pts={0:"0",2**1200:"S", d['sa']:"sa0",d['sb']:"sb0",
         sum(d["arcs"][0][-1]["j"]):"ja0",sum(d["arcs"][1][-1]["j"]):"jb0"}
    prev=0
    prevj=2**1200
    final='open LateChord.Cert (Sum ArcData WallData join score)\n\n'
    for sym,arc in zip([True,False],d['arcs']):
        flag='true' if sym else 'false'
        kind="sym" if sym else "single"
        code='A' if sym else 'B'
        tot=0
        groups=[]
        for idx in range(0,len(arc),batch):
            body='open LateChord.Cert (Sum ArcData join)\n\n'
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
                body+=f"""private theorem ok{name} : panel{name}.Valid r0 {m} {flag} := by
  constructor <;> decide +kernel

private def total{name} : ℤ := {s}

private theorem calc{name} : WideChord.Check.integral panel{name}.prim = total{name} :=
  by decide +kernel

"""
                items.append(f'(ok{name}.one ht calc{name})')
                prev,prevj=r,jr
            left,right,ji,jf=[pts.get(u,str(u))for u in [l,r,jl,jr]]
            body+=f"""def subtotal{group} : ℤ := {sub}

theorem checked{group} : Sum r0 {m} {flag} {len(rows)}
    {left} {right}
    {ji} {jf} subtotal{group} := by
  have h := {combine(items)}
  exact h.replace (by decide +kernel)
"""
            deps.append(emit('DPBatch'+tag+group,['LLCollect','DPProbeData'],body,'Arc polynomials at probe '+tag+', group '+group))
            groups.append('checked'+group)
            tot+=sub
        ends="0 sa0 S ja0" if sym else "sa0 sb0 ja0 jb0"
        final+=f"""def {kind}Tot : ℤ := {tot}

theorem {kind}Sum : Sum r0 {m} {flag} {len(arc)} {ends} {kind}Tot := by
  have h := {combine(groups)}
  exact h.replace (by decide +kernel)

"""
    n,k=map(len,d["arcs"])
    final+=f"""theorem net : 0 < score r0 wd ja0 jb0 symTot singleTot ({sign}) {mag} := by
  decide +kernel

theorem evidence : Evidence := by
  have hp := symSum.initial
  have hq := singleSum
  unfold LateChord.Cert.Sum at hq
  have hc : {n}+{k} ≤ 1000 := by decide
  obtain ⟨ha, hb⟩ := panel_markers hp hq hc (by positivity) hv
  have h := anchor ha hb
  exact ⟨h, signed (wd:=wd) (i:={sign}) (mag:={mag}) ht h wall hp hq hc
    (by norm_num) (by decide) net⟩
"""
    emit('DPResult'+tag,['DPTotal','DPEvidence']+deps,final,"Signed bound at probe "+tag)
    print(tag,n+k,"arc panels")

if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument("windows",nargs="*",type=int)
    for i in p.parse_args().windows or [1]:
        for side,d in enumerate(json.loads((root/f"deep{i}.json").read_text())):
            run(i,side,d)
