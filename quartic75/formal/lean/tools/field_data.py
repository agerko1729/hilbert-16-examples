"""Reproduce the decimal constants of Quartic75.FieldData.
No floating-point arithmetic. The default action only checks the file.
Run from the Lean project directory with
    python -I -B tools/field_data.py PATH-TO-coefficients.json
"""
from pathlib import Path
import argparse
import hashlib
import json
import re

def emit(name, value):
    if not re.fullmatch(r"[+-]?[0-9]+(\.[0-9]+)?", value):
        raise ValueError(name)
    if value == "1":
        return f"def {name} : ℚ := 1\n"
    sign = "-" if value.startswith("-") else ""
    integer, digits = value.lstrip("-+").split(".")
    first = digits[:30].ljust(30,"0")
    digits = digits[30:]
    lines = [digits[i:i+90] for i in range(0, len(digits),90)]
    prefix = int(integer+first)
    # Reverse the encoding down to the last digit, without converting
    # the long suffix to an integer.
    head = str(prefix).zfill(31)
    back = sign + head[:-30] + "." + head[-30:] + "".join(lines)
    if back != value: raise ValueError(name+" does not round-trip")
    var = name+"Tail"
    out = [f"private def {var} : List String :=",
           "  ["+",\n   ".join('"'+v+'"' for v in lines)+"]", "",
           f"def {name} : ℚ := {sign}(decimal {prefix} {var})",""]
    nd = 30 if name=="ordinaryScale" else 14
    k=prefix//(10**(30-nd))
    lo,hi=(-k-1,-k) if sign else (k,k+1)
    out.extend([f"theorem {name}_bounds :",
                f"    {lo} / {10**nd} ≤ {name} ∧",
                f"    {name} ≤ {hi} / {10**nd} := by",
                f"  unfold {name}",
                f"  have h := decimal_bounds {prefix} {var}",
                "  push_cast at h",
                "  constructor <;> linarith [h.1, h.2]"])
    return "\n".join(out)+"\n"

def generate(data):
    data = data.replace(b'\r\n', b'\n').replace(b'\n', b'\r\n')
    digest = hashlib.sha256(data).hexdigest()
    if digest!="03fc939d94dda083a793f327e14f0083d85da8abf5c72116df6ea37075f3d19c":
        raise ValueError("Unexpected SHA-256 of coefficients.json")
    values = json.loads(data)
    if values["epsilon_power"]!=-50000000: raise ValueError("Wrong epsilon")
    items = list(values["geometry"].items())
    items.extend(zip(["a0","a1","a2","a3","a4","a5","g","t0","t1","t3","t5"],
                     values["omega"],strict=True))
    items.extend(zip(["y1","y2","y3","y4","y5","y6","gamma"],values["Y"],strict=True))
    items.append(("ordinaryScale",values["ordinary_scale"]))
    if len(items)!=24: raise ValueError("Wrong number of constants")
    return ("import Quartic75.FieldDecimal\n\n"
            "/-!\n# Fixed decimal inputs for the quartic\n\n"
            "Generated from `coefficients.json` by `tools/field_data.py`.\n"
            "Input SHA-256\n`"+digest+"`\n-/\n\n"
            "namespace Quartic75.Data\n\n"+ "\n".join(emit(n,v) for n,v in items)
            +"\nend Quartic75.Data\n")

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file",type=Path)
    parser.add_argument("--write",action="store_true")
    args=parser.parse_args()
    data=generate(args.file.read_bytes())
    output=Path(__file__).resolve().parents[1]/"Quartic75"/"FieldData.lean"
    if args.write: output.write_text(data,encoding="utf-8",newline="\n")
    if data!=output.read_text(encoding="utf-8"):
        raise SystemExit("FieldData.lean does not match coefficients.json")
    print("Checked every digit of the 24 fixed rational inputs.")
