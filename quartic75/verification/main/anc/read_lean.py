"""Restore the exact Lean modules from the numbered UTF-8 listings in lean/.

No project code is executed. Use a freshly extracted directory.
Run from anc with python -I -B read_lean.py or add --check to verify only.
"""
import argparse
import hashlib
from pathlib import Path
import re

NAME = rb"Quartic75/(?:[A-Za-z]+/)?[A-Za-z][A-Za-z0-9_]*\.lean"
HEADER = re.compile(rb"==== ("+NAME+rb") ([0-9a-f]{64}) ([0-9]+) ====\n")
NUMBER = re.compile(rb"0X[0-9a-f]+")
ROOT = Path(__file__).resolve().parent/"lean"
LISTINGS_DIGEST = "fdc07b73f3c76f8a99ef7964d9509afc2a93bd836bfbcae5bbc2e45233de9840"

def need(condition, error):
    if not condition:
        raise ValueError(error)

def unpack(data):
    data = data.replace(b"\r\n", b"\n")
    pos = 0
    while pos < len(data):
        h = HEADER.match(data,pos)
        need(h, "expected module header at byte "+str(pos))
        name, digest, length = h.groups()
        name = name.decode("ascii")
        end = h.end()+int(length)
        need(data[end:end+1] == b"\n", name+" length")
        source = data[h.end():end]
        source = NUMBER.sub(lambda m:str(int(m[0],16)).encode("ascii"),source)
        need(hashlib.sha256(source).hexdigest().encode("ascii")==digest, name+" source digest")
        yield name, source
        pos = end+1

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check",action="store_true")
    check = p.parse_args().check
    raw = (ROOT/"Listings.txt").read_bytes().replace(b"\r\n",b"\n")
    need(hashlib.sha256(raw).hexdigest()==LISTINGS_DIGEST,"Listings.txt digest")
    manifest = raw.decode("ascii").splitlines()
    seen = set()
    missing = {}
    for line in manifest:
        m = re.fullmatch(r"([0-9a-f]{64})  (Source[0-9]{2}\.txt)",line)
        need(m, "bad Listings.txt entry")
        digest, filename = m.groups()
        data = (ROOT/filename).read_bytes().replace(b"\r\n",b"\n")
        need(hashlib.sha256(data).hexdigest()==digest, filename+" listing digest")
        for name,source in unpack(data):
            need(name.lower() not in seen, "repeated entry "+name)
            seen.add(name.lower())
            path = ROOT/name
            need(path.resolve() == path, "unexpected link "+name)
            if path.exists():
                need(path.read_bytes()==source, "source mismatch "+name)
            else:
                need(not check, "missing source "+name)
                missing[path] = source
    need(seen, "empty listings")
    for path,source in missing.items():
        path.parent.mkdir(exist_ok=True,parents=True)
        with path.open("xb") as f: f.write(source)
    print("Verified",len(seen),"modules. Wrote",len(missing),"files.")

if __name__=="__main__":
    main()
