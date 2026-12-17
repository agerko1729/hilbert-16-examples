"""Render proposed endpoint and polynomial lists as integer literals."""
from pathlib import Path
import json
d=json.loads(Path('samples.json').read_text())
template="""import MCCheck

/-! # Candidate polynomials for one endpoint. Checked in MCVerify%i. -/
namespace MidChord.Check
open Poly
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 6000000
"""
for i,(a,b,k,u,w,r,direction) in enumerate(d):
    txt=template%i
    for key,cs in zip(['k','u','w','prim'],[k,u,w,r]):
        txt+=f'\ndef {key}{i} : P :=\n  ['+',\n   '.join(map(str,cs))+']\n'
    txt+=f'\ndef b{i} : ℤ :=\n  {b}\n\ndef L{i} : ℤ :=\n  {a}\n'
    txt+=f'\ndef sample{i} : Sample := ⟨L{i},b{i},k{i},u{i},w{i},prim{i}⟩\nend MidChord.Check\n'
    Path(f'MCSample{i}.lean').write_text(txt,encoding="utf8",newline="\n")
