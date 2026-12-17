"""Generate Lean input for the seven kinds of peak integrals.

Rounding reduces the source volume. Every polynomial is checked
against the defining residuals after rounding, in the Lean kernel.
"""
from pathlib import Path
import json
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from make_pk import literal_poly, combine
root=Path(__file__).resolve().parent
S=2**1200
batch=4

def pack(p,name):
    h=2**(1200-(448 if name=='j' else 430))
    q=[((a+h//2)//h)*h for a in p]
    while q and not q[-1]:q.pop()
    return tuple(q)

def lit(t):
    if t==S:return 'Dyadic.S'
    if t==0:return '0'
    s='-' if t<0 else ''
    x=abs(t)
    n=(x&-x).bit_length()-1
    if n<80:return f'({t})'
    return f'({s}{x>>n}*2^{n})'

def emit(name,imports,tag,body,title):
    ns='PeakEarly.Cert.P'+tag
    s=''.join('import '+n+'\n'for n in imports)+f"""
/-! # {title} -/

namespace {ns}
open MidChord.Poly MidChord.Poly.Model
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option Elab.async false

"""+body+'\nend '+ns+'\n'
    p=root/(name+'.lean')
    if not p.exists() or p.read_text('utf8')!=s:p.write_text(s,'utf8',newline='\n')
    return name

def gen(tag,kind,rows):
    prev=0
    ji=jf=None
    subs=[]
    ans=0
    imports=[]
    for idx in range(0,len(rows),batch):
        items=[]
        body=''
        total=0
        kk=f'{kind}{idx//batch}'
        for seq,row in enumerate(rows[idx:idx+batch],idx):
            k=f'x{seq}'
            pol={n:pack(row.get(n,[]),n) for n in ('j','f','g','e','b','u','w')}
            if kind in ('top','wall'):pol['j']=(S,)
            if kind=='low':pol['u']=pack(row['v'],'u')
            if jf is None:
                ji=jf=sum(pol['j'][::2])-sum(pol['j'][1::2])
            if not items:l,jl=prev,jf
            a,b,ja,jb=prev,row['h'],jf,sum(pol['j'])
            names={}
            names[()]='[]'
            names[(S,)]='[Dyadic.S]'
            ref=[]
            for label,v in pol.items():
                if v not in names:
                    names[v]=label+k
                    body+=f'private def {label}{k} : P := {literal_poly(v)}\n\n'
                ref.append(names[v])
            body+=f'private def {k} : Arc :=\n  ⟨'+',\n   '.join(list(map(lit,[a,b,ja,jb]))+ref)+'⟩\n\n'
            val=2*sum(pol['f'][1::2])
            if kind=='patch':val=2*sum(pol['g'][1::2])-val
            total+=val
            body+=f"""private theorem ok{k} : {k}.Valid (input .{kind} l0 a0) .{kind} := by
  constructor <;> decide +kernel

private def weight{k} : ℤ := {lit(val)}

private theorem calc{k} : {k}.integral .{kind} = weight{k} := by decide +kernel

"""
            items.append(f'(ok{k}.one left calc{k})')
            prev,jf=b,jb
        ans+=total
        body+=f"""def total{kk} : ℤ := {lit(total)}

theorem check{kk} : Sum (curve .{kind} F0 (val a0)) {len(items)}
    {lit(l)} {lit(prev)}
    {lit(jl)} {lit(jf)} total{kk} := by
  have h := {combine(items)}
  exact h.replace (by decide +kernel)
"""
        file=f'PEBatch{tag}{kind.title()}{idx//batch}'
        imports.append(emit(file,['PECollect','PEProbeData'],tag,body,f'Probe {tag}, {kind} group {idx//batch}'))
        subs.append('check'+kk)
    assert prev==S
    body=f"""def {kind}End : ℤ := {lit(jf)}
def {kind}Sum : ℤ := {lit(ans)}

theorem {kind}Bound : Verify.Sum (curve .{kind} F0 (val a0)) (val {kind}End) (val {kind}Sum) := by
  have ht := {combine(subs)}
  have h : Sum (curve .{kind} F0 (val a0)) {len(rows)} 0 Dyadic.S
      {lit(ji)} {kind}End {kind}Sum := ht.replace (by decide +kernel)
  exact h.all left (by decide) (by decide +kernel)
"""
    return emit('PEGroup'+tag+kind.title(), imports,tag,body,kind.title()+f' integral at probe {tag}')

def main():
    com=json.loads((root/'early_common.json').read_text())
    common=[gen('00',k,com[k])for k in ('top','jump')]
    for i in [0,1]:
        for e,d in enumerate(json.loads((root/f'early{i}.json').read_text())):
            tag=f'{i}{e}'
            groups=[gen(tag,k,d[k]) for k in (['ratio']if i==0 else [])+['wall','low','base','patch']]
            imports=['PEScoreCheck','PEScore']+common+groups
            pos=i!=e
            direction='(1:ℝ)' if pos else '(-1:ℝ)'
            sign='true' if pos else 'false'
            near='true' if i==0 else 'false'
            mk='ratioEnd' if i==0 else '0'
            body=f"""private theorem turnAcc : turnOK l0 lowEnd := by decide +kernel
private theorem net : signOK {sign} {near} l0 {mk} P00.jumpSum lowSum baseSum patchSum P00.topSum wallSum := by
  decide +kernel

theorem signed : 1/10^42 < {direction} * test F0 := by
"""
            if i==0:
                body+="""  have hk := score_near left net
  have hr : Verify.Ratio F0 (val ratioEnd)⁻¹ :=
    .inl ⟨hk.1,_,_,ratioBound,hk.2,rfl⟩
"""
            else:
                body+="""  have hr : Verify.Ratio F0 0 := .inr ⟨score_far left net,rfl⟩
"""
            body+="""  have he := Verify.score_error win turn hr P00.jumpBound lowBound baseBound patchBound
    P00.topBound wallBound (check_turn left turnAcc)
  have hv := Verify.score_margin he (score_sign left net)
"""
            body+=('  change 1/10^42 < test F0 at hv\n' if pos else '  change test F0 < -1/10^42 at hv\n')+'  linarith only [hv]\n'
            emit('PEResult'+tag,imports,tag,body,'Signed period bound at probe '+tag)
            print(tag, 'generated')
if __name__=='__main__':main()
