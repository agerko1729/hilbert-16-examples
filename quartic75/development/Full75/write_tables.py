"""Emit Lean input lists, without any assertion of their correctness.

The omitted tail of each row is exactly zero. Even encodings
represent nonnegative coefficients. Odd encodings represent negatives. Existing matching files are left untouched.
"""
import argparse
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from score import read


def encode(row):
    entries = ("  " + hex(2*i if i>=0 else -2*i-1) for i in row)
    return "full_row%[\n" + ",\n".join(entries) + "]"


def emit(data, label, path):
    ns = "Full75.Tab"+label
    p = path/("FOTab"+(label or "Label")+".lean")
    body = ["import FOReadRow","import FOTable", "",
            "/-! # Proposed coefficients of the full-oval integral -/",
            "namespace "+ns,
            "set_option autoImplicit false",
            "set_option maxRecDepth 8192",
            "set_option maxHeartbeats 4000000",""]
    if label:
        i=int(label)
        body += ["def lo : ℤ := "+str(data["grid"][i]),
                 "def hi : ℤ := "+str(data["grid"][i+1]),""]
        fields={"L":"lam","A":"A","F":"F"}
    else:
        fields={"b":"b","V":"V","ρ":"rho","β":"beta"}
    for nm,key in fields.items():
        rows=data["models"][key+label]
        rnames=[]
        for j,row in enumerate(rows):
            rname=nm+str(j)
            body+=["private def "+rname+" : MidChord.Poly.P :=\n  "+encode(row)]
            rnames.append(rname)
        body+=["def "+nm+" : Level.Rows := ["+",".join(rnames)+"]",""]
    if label:
        body += ["def box : Table.Box := ⟨lo,hi,L,A,F⟩"]
    else:
        body += ["def label : Table.Label := ⟨b,V,ρ,β⟩"]
    body += ["","end "+ns,""]
    txt="\n".join(body).encode("utf-8")
    if not p.exists() or p.read_bytes()!=txt:
        p.write_bytes(txt)
    print(p.name,len(txt))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--input",default="candidate.json.gz")
    p.add_argument("--dir",type=Path,default=Path("."))
    p.add_argument("--boxes",default="012345")
    a=p.parse_args()
    d=read(a.input)
    assert d["bits"]==2240 and d["grid"][-1]==128 and all(x in "012345" for x in a.boxes)
    emit(d,"",a.dir)
    for b in a.boxes:
        emit(d,b,a.dir)


if __name__=="__main__":
    main()
