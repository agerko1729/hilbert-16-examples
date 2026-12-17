"""Create text listings for the arXiv distribution. Binary files are unnecessary."""
from pathlib import Path
import hashlib, re, sys
HERE = Path(__file__).resolve().parents[1]/"compact"
sys.path.insert(0,str(HERE))
from read_lean import HEADER, unpack

BIG = re.compile(rb"(?<![0-9a-zA-Z_])[1-9][0-9]{79,3199}(?![0-9a-zA-Z_])")
TABLES = ["anc/lean/Quartic75/Full/FOTab"+s+".lean" for s in ["0","1","2","3","4","5","Label"]]
PREFIX = "anc/lean/"
NOTE = """Before building from the arXiv source
======================================

Start in anc and run

  python -I -B read_lean.py
  python -I -B make_full.py

The first command separates the Lean modules in the numbered UTF-8
listings in lean/. The header of each module gives its filename, its
SHA-256 digest after decoding and its length in bytes before decoding.
Only long decimal integers may be encoded as hex with the prefix 0X.
The script converts them back to decimal and checks every digest.
Literals with the ordinary prefix 0x are unchanged.

The second command regenerates seven large files of proposed coefficients.
It needs python-flint. See FullTables.txt in anc for versions and checks.
Neither command replaces a different file already in place. To verify an
existing set of files add --check to each command. Then proceed with
the instructions below or those in lean/FULL.txt.

An optional comparison in anc is

  python -I -B compare_field.py

It parses the field formulas in the restored Lean files and checks
all 90 rational entries in monomials.txt. This check uses Python
and python-flint. It is separate from the Lean proof.

"""
def sha(v):return hashlib.sha256(v).hexdigest()

def render(mods):
    out = {}
    count = 0
    buf = bytearray()
    def flush():
        if buf:
            name = "Source%02d.txt" % (len(out)+1)
            out[name] = bytes(buf)
            buf.clear()
    for k,v in sorted(mods.items()):
        if b"0X" in v:
            raise ValueError("reserved token conflict in "+k)
        data = BIG.sub(lambda m:b"0X"+format(int(m[0]),"x").encode("ascii"),v)
        h = ("==== %s %s %d ====\n"%(k,sha(v),len(data))).encode("ascii")
        if not HEADER.fullmatch(h):raise ValueError("invalid header "+k)
        if len(buf)+len(h)+len(data)+1 > 4_000_000:flush()
        buf += h + data + b"\n"
        count += 1
    flush()
    if {k:v for b in out.values() for k,v in unpack(b)} != mods:
        raise ValueError("listing round trip")
    out["Listings.txt"] = "".join(sha(v)+"  "+k+"\n"for k,v in out.items()).encode("ascii")
    return out

def encode(files):
    out = files.copy()
    for k in TABLES: del out[k]
    for s in ("make_full.py","FullTables.txt","read_lean.py","compare_field.py"):
        out['anc/'+s]=(HERE/s).read_bytes()
    for s in ("anc/README.txt","anc/lean/FULL.txt"):
        out[s] = NOTE.encode()+out[s]
    mods={}
    for k in list(out):
        if k.startswith(PREFIX+"Quartic75/") and k.endswith(".lean") and b"\r" not in out[k] and not k.endswith('/FOSeventyFive.lean'):
            mods[k[len(PREFIX):]] = out.pop(k)
    out.update((PREFIX+k,v) for k,v in render(mods).items())
    script = "anc/read_lean.py"
    key = b"REPLACE_AT_PACKAGING"
    if out[script].count(key) != 1: raise ValueError("missing manifest placeholder")
    out[script]=out[script].replace(key, sha(out[PREFIX+"Listings.txt"]).encode("ascii"))
    if len(out)>=100 or sum(map(len,out.values()))>=50_000_000:
        raise ValueError("Distribution too large")
    return out
