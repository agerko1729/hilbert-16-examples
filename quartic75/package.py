"""Package the identical pdfLaTeX paper for arXiv and Hexagon.

Run 'python -I -B package.py OUTPUT_DIRECTORY' with the standard library.
Only the ancillary materials differ. Use a fresh output directory.
"""
import hashlib
from pathlib import Path
import re
import sys
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

HERE = Path(__file__).resolve().parent
ANC = HERE / "verification/companion/anc"
LINK = "https://github.com/agerko1729/hilbert-16-examples/blob/quartic75-v1/quartic75/verification/companion/anc/"

GUIDE = """Numerical and analytic support for the exact count
==================================================

Use the single main.tex at the root to typeset the article. Nothing
in anc/ is needed for typesetting. To check the numerical estimates
from anc/ with python-flint 0.9.0 available, run

    python -I -B check_all.py --parallel
    python -I -B cycles.py --anc Paper75/arxiv/anc

A full run reports 14 full commands passed and 75 ordered brackets
checked. Preserve the mixed line endings used by numerics.sha256.
The files coefficients.json here and in Paper75/arxiv/anc/ are
identical. They and the exact-decimal brackets in cycles.csv should
be read as rational strings, never rounded to machine floats.

The paper gives the proof and maps the estimates to the proof notes.
In this package barrier.md and clearance.md are text versions of
the two clearance notes. References to earlier construction files
in the notes have their original meaning. The historical TeX files
and the full Lean project are in the versioned repository.

https://github.com/agerko1729/hilbert-16-examples/tree/quartic75-v1/quartic75

The mathematical claims in an individual historical note concern
only its stated range. The paper combines all of the ranges.
Lean covers degree, the lower bound and hyperbolicity. The exact
upper bound, configuration and persistence use the written argument.
"""


def clearance_note(p):
    """Convert auxiliary TeX prose to Markdown with numbered math displays."""
    s = p.read_text(encoding="utf-8")
    if p.stem == "barrier":
        s = "# A barrier outside the circle\n\n" + s[s.index(r"\begin{proposition}"):]
        s = s.split(r"\input{clearance}")[0] + "\nContinue with [clearance.md](clearance.md).\n"
    else:
        s = s.replace("the preceding proposition", "[the barrier estimate](barrier.md)")
    labels = re.findall(r"\\begin\{equation\}\\label\{(.+?)\}", s)
    for i, name in enumerate(labels, 1):
        s=s.replace(r"\begin{equation}\label{"+name+"}",r"\[\tag{"+str(i)+"}")
        s=s.replace(r"\eqref{"+name+"}","("+str(i)+")")
    s=s.replace(r"\end{equation}",r"\]")
    s=s.replace(r"\begin{gather*}", r"\[\begin{gathered}")
    s=s.replace(r"\end{gather*}", r"\end{gathered}\]")
    s=re.sub(r"\\section\*\{(.+?)\}",r"# \1",s)
    s=re.sub(r"\\paragraph\{(.+?)\}",r"### \1",s)
    s=re.sub(r"\\begin\{(proposition|proof)\}(?:\\label\{.*?\})?",lambda m:"## "+m[1].title()+"\n",s)
    s=re.sub(r"\\end\{(?:proposition|proof)\}", "", s)
    s=re.sub(r"\\texttt\{([^{}]+)\}",lambda m:chr(96)+m[1].replace(r"\_", "_")+chr(96),s)
    return s.strip().encode("utf-8")+b"\n"


def make_files(include_checks):
    files = {name:(HERE/"paper"/name).read_bytes()
             for name in ("main.tex", "configuration.pdf", "contours.pdf")}
    files["anc/coefficients.json"] = (ANC/"Paper75/arxiv/anc/coefficients.json").read_bytes()
    files["anc/cycles.csv"] = (HERE/"cycles.csv").read_bytes()
    if not include_checks:
        return files
    files["anc/README.txt"]=GUIDE.encode("utf-8")
    files["anc/cycles.py"]=(HERE/"cycles.py").read_bytes()
    for p in sorted(ANC.rglob("*")):
        if not p.is_file():
            continue
        rel=p.relative_to(ANC).as_posix()
        if rel in ["README.txt","Paper75/arxiv/anc/README.txt"]:
            continue
        key="anc/"+rel
        if p.suffix==".tex":
            if rel.startswith("After75/escape/"):
                files[key[:-4]+".md"]=clearance_note(p)
            continue
        if p.suffix==".md":
            def rewrite(m):
                ref=m[1]
                old=(p.parent/ref).resolve().relative_to(ANC).as_posix()
                if old.startswith("After75/escape/"):
                    return "]("+ref[:-4]+".md)"
                return "]("+LINK+old+")"
            files[key]=re.sub(r"\]\(([^)]*\.tex)\)",rewrite,p.read_text(encoding="utf-8")).encode("utf-8")
        elif p.suffix in {".py",".json",".sha256",".txt"}:
            files[key]=p.read_bytes()
    for record in files["anc/numerics.sha256"].decode("ascii").splitlines():
        h, path = record.split("  ",1)
        if hashlib.sha256(files["anc/"+path]).hexdigest()!=h:
            raise ValueError("Changed numerical file: "+path)
    return files


def write_zip(path,files):
    with ZipFile(path,"x") as z:
        for key, data in sorted(files.items()):
            zi=ZipInfo(key,date_time=(2026,12,17,0,0,0))
            zi.create_system=3
            zi.external_attr=0o100644<<16
            z.writestr(zi,data,compress_type=ZIP_DEFLATED,compresslevel=9)
    print(path.name, len(files), "files", hashlib.sha256(path.read_bytes()).hexdigest())


if __name__=="__main__":
    if len(sys.argv)!=2:
        raise SystemExit(__doc__)
    dest=Path(sys.argv[1])
    dest.mkdir(parents=True,exist_ok=True)
    for name in ("arxiv","hexagon"):
        write_zip(dest/("quartic75-"+name+".zip"), make_files(name=="arxiv"))
