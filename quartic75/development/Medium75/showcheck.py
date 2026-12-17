"""Templates for the eight integer checks. No numbers from FLINT are trusted."""
from pathlib import Path
for i in range(8):
    sigma=1 if i%4 in (0,3) else -1
    txt=f"""import MCSample{i}
import MCVerifyBase

/-! # Integer checks for {'left' if i%2==0 else 'right'} test {i//2+1} -/
namespace MidChord.Check
open Poly
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 40000000
set_option Elab.async false

theorem integer{i} : 4*S^2 < ({sigma}:ℤ)*sample{i}.integral*10^192 := by decide +kernel

theorem valid{i} : Valid sample{i} where
"""
    for k in ['k','u','w','r','upos','wneg','ini','term','ode','usq','wsq','r_res']:
        txt+=f'  {k} := by decide +kernel\n'
    txt+=f'\n#print axioms valid{i}\nend MidChord.Check\n'
    Path(f'MCVerify{i}.lean').write_text(txt,encoding="utf8",newline="\n")
