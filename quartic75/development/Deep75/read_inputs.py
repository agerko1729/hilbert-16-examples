"""Translate finite decimal data to ratios. RCRead.verified checks every digit."""
import re
from pathlib import Path
import sys

base=Path(__file__).resolve().parent
names='p q t d m a0 a1 a3 a4 a5 g t0 t1 t3 t5'.split()
raw=(base.parent/'Paper75'/'lean'/'Quartic75'/'FieldData.lean').read_text(encoding='utf8')
sys.set_int_max_str_digits(70000)
S=2**54216

def frac(z):
    f=re.search(r'private def '+z+r'Tail : List String :=\s*(\[[^]]*\])\s*'
         r'def '+z+r' : ℚ := (-?)\(decimal (\d+) '+z+r'Tail\)',raw)
    suffix=''.join(re.findall('"([0-9]+)"',f.group(1)))
    return int(f.group(2)+f.group(3)+suffix),30+len(suffix)
def rounded(z):
    if z=='a2':return S
    if z=='c' or z=='e':
        a,k=frac('t')
        b=10**k
        return S*(b*b-a*a if z=='c' else 2*a*b)//(b*b+a*a)
    a,k=frac(z)
    return (-1 if a<0 else 1)*(S*abs(a)//10**k)

def source(z):
    a,k=frac(z)
    sign='-' if a<0 else ''
    # Numerals are exact. Lean checks the equality to the original string blocks.
    f=f"""def {z}N : ℤ := {abs(a)}
def {z}D : ℤ := 10^{k}
def {z} : ℤ := {sign}round {z}N {z}D

theorem {z}_exact : (Data.{z}:ℝ) = {sign}(({z}N:ℝ)/{z}D) := by
  unfold Data.{z}
"""
    if sign:
        f+='  rw [Rat.cast_neg,neg_inj]\n'
    f+=f"""  apply verified <;> decide +kernel

theorem {z}_fit : |(S:ℝ)*(Data.{z}:ℝ) - ({z}:ℝ)| ≤ 1 := by
"""
    if sign:
        f+=f"  rw [{z}_exact]\n  exact negate_fit (round_fit rfl (by unfold {z}D; positivity))\n"
    else:
        f+=f"  exact round_fit {z}_exact (by unfold {z}D; positivity)\n"
    return f+'\n'

def emit(name,nms):
    header="""import RCRead

/-! # Exact decimal numerators and their scaled integer approximations -/
namespace EllipseRef.Input
open Quartic75
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 20000000
set_option Elab.async false

"""
    f=header+''.join(source(k) for k in nms)+'end EllipseRef.Input\n'
    p=base/(name+'.lean')
    if not p.exists() or f!=p.read_text('utf8'):p.write_text(f,encoding='utf8',newline='\n')

if __name__=='__main__':
    emit('RCReadShort',[z for z in names if z!='a3'])
    from read_long import source as long_source
    long_source()
