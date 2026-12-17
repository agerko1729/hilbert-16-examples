"""Check the release manifest and ZIP members. No proof programs are run."""
import hashlib
import re
from pathlib import Path
from zipfile import ZipFile
from runpy import run_path

HERE = Path(__file__).resolve().parent


def manifest(root, name):
    seen=set()
    for line in (root/name).read_text(encoding="utf-8").splitlines():
        h, name = line.split("  ",1)
        obj=(root/name).resolve()
        if not obj.is_relative_to(root) or obj in seen:
            raise ValueError("Invalid path: "+name)
        seen.add(obj)
        if hashlib.sha256(obj.read_bytes()).hexdigest()!=h:
            raise ValueError("Digest mismatch: "+name)
    return len(seen)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    n=manifest(HERE,"SHA256SUMS.txt")
    assert manifest(HERE/"verification","SHA256SUMS.txt")==152
    assert manifest(HERE/"verification/companion/anc","numerics.sha256")==32
    assert len(list((HERE/"formal/lean/Quartic75").rglob("*.lean")))==1401
    field=(HERE/"formal/coefficients.json").read_bytes()
    assert field==(HERE/"verification/main/anc/coefficients.json").read_bytes()
    make_files=run_path(str(HERE/"package.py"))["make_files"]
    for kind in ("arxiv","hexagon"):
        expected=make_files(kind=="arxiv")
        assert expected["anc/coefficients.json"]==field
        assert [k for k in expected if k.endswith(".tex")]==["main.tex"]
        with ZipFile(HERE/f"quartic75-{kind}.zip") as z:
            assert sorted(z.namelist())==sorted(expected)
            for file, data in expected.items():
                assert z.read(file)==data, file
        print(kind, len(expected), "members checked")
    tex=(HERE/"paper/main.tex").read_text(encoding="utf-8")
    labels=re.findall(r"\\label\{([^}]+)\}",tex)
    assert len(set(labels))==len(labels)
    assert not set(re.findall(r"\\(?:eqref|ref)\{([^}]+)\}",tex))-set(labels)
    citations=re.findall(r"\\cite(?:\[[^]]*\])?\{([^}]+)\}",tex)
    cited={k.strip() for group in citations for k in group.split(",")}
    bib=re.findall(r"\\bibitem\{([^}]+)\}",tex)
    assert cited==set(bib) and len(cited)==len(bib)
    print(n, "release digests checked.")
    print(len(labels),"unique labels and",len(cited),"bibliography entries checked.")


if __name__=="__main__":
    main()
