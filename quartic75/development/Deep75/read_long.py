"""Check the longest coefficient in short groups of decimal blocks."""
from read_inputs import raw,frac,base
import re

n,nd=frac('a3')
strings=re.findall('"([0-9]+)"',re.search(r'private def a3Tail : List String :=\s*\[([^]]*)\]',raw).group(1))
size=3
header="""import RCChunks

/-! # Checking the long coefficient without rational arithmetic on its suffix -/
namespace EllipseRef.Input
open Quartic75
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
set_option Elab.async false

"""
def balanced(a):
    if len(a)==1:return a[0]
    k=len(a)//2
    return '(Chunk.join '+balanced(a[:k])+' '+balanced(a[k:])+')'

def emit(key,s):
    path=base/(key+'.lean')
    s+='\nend EllipseRef.Input\n'
    if not path.exists() or path.read_text('utf8')!=s:
        path.write_text(s,encoding='utf8',newline='\n')
def source():
    s=header
    ns=[]
    for k in range(0,len(strings),size):
        v=strings[k:k+size]
        nm=f'c{k//size:02d}'
        ns.append(nm)
        s+=f'private def {nm} : Chunk where\n  text := ["'+'",\n    "'.join(v)+'"]\n'
        u=''.join(v)
        s+=f'  value := {int(u)}\n  digits := {len(u)}\n'
        s+='  val_ok := by decide +kernel\n  digits_ok := by decide +kernel\n\n'
    s+='private def blocks := '+balanced(ns)+'\n'
    s+=f"""
def a3N : ℤ := {hex(n)}
def a3D : ℤ := 10^{nd}
def a3 : ℤ := round a3N a3D

private theorem joinWords (w : Chunk) {{n : ℕ}} {{ss : List String}}
    (he : w.text = ss) (hn : ((n*10^w.digits+w.value:ℕ):ℤ) = a3N)
    (hd : (10:ℤ)^(30+w.digits) = a3D) : (Data.decimal n ss:ℝ) = (a3N:ℝ)/a3D := by
  rw [← he]
  exact exact_join w hn hd

theorem a3_exact : (Data.a3:ℝ) = (a3N:ℝ)/a3D := by
  unfold Data.a3
  apply joinWords blocks
  · rfl
  · decide +kernel
  · decide +kernel

theorem a3_fit : |(S:ℝ)*(Data.a3:ℝ) - (a3:ℝ)| ≤ 1 :=
  round_fit a3_exact (by unfold a3D; positivity)

#print axioms a3_fit
"""
    emit('RCReadLong',s)
if __name__=='__main__':
    source()
