"""Compare every input digit with its Lean definition. Pass --write to emit it."""
from pathlib import Path
import sys,json
def source(loc):
    data=json.loads(Path(loc).read_text())
    assert all(str(int(z))==z for z in data.values()) and int(data["a2"])==10**410
    assert set(data)==set("w0 p q d xm xi a0 a1 a2 a3 a4 a5 g t0 t1 t3 t5 y1 y2 y3 y4 y5 y6 gamma".split())
    s=["import Quartic77.Algebra","","/-! # Rational input values for the integer-exponent example -/","",
       "namespace Quartic77.Input","",
       "def scale : ℚ := 10 ^ 410",
       "def Huge : ℚ := 10 ^ 50000",
       "def eps : ℚ := 1 / Huge ^ 2500",""]
    for k,v in data.items():
        s.extend([f"def {k} : ℚ :=",f"  ({v}) / scale" if k!="a2" else "  1",""])
    s+=["def approx : Params where","  m := 2789","  eps := eps"]
    s+=["  "+k+" := "+k for k in data if k not in {"xm","xi"}]
    s.extend(["","def configured (p' q' t0' : ℚ) : Params :=",
              "  { approx with p := p', q := q', t0 := t0' }","","end Quartic77.Input"])
    return "\n".join(s)+"\n"
def main():
    origin=Path(__file__).resolve().parent
    text=source(origin/"input.json")
    out=origin.parent/'formal/lean/Quartic77/Input.lean'
    if '--write' in sys.argv:
        out.write_text(text,encoding='utf-8',newline='\n')
    elif out.read_text(encoding="utf-8")!=text:
        raise ValueError("The Lean inputs differ from input.json.")
    print("24 rational entries exactly match Input.lean.")
if __name__=="__main__":main()
