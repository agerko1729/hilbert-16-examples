"""Typeset input.json and optionally check both appendices of the PDF."""
from pathlib import Path
import json
import re
import sys

base = Path(__file__).resolve().parent
data = json.loads((base / "input.json").read_text())
labels = dict(w0="w_0",p=r"p_{\rm in}",q=r"q_{\rm in}",d="d",xm="x_-",xi=r"\xi",
              g="G",t0=r"t_{0,\rm in}",t1="t_1",t3="t_3",t5="t_5",gamma=r"\gamma")
labels.update({f"a{i}": "A_{%d,%d}"%(1+i//3,i%3) for i in range(6)})
labels.update({f"y{i}": r"\hat y_%d"%i for i in range(1,7)})

def source():
    pages = [r"""\clearpage
\section{Numerators for the field with exponent 2789}\label{sec:intinputs}
Join the six lines in each entry and divide by $10^{410}$.
The subscript $\mathrm{in}$ identifies each of the three values
replaced by the formulas in Section~\ref{sec:integer}."""]
    headings = ["Geometry", "The two quadratics", "Pressure and first normalized control",
                "Remaining normalized controls"]
    for j in range(4):
        if j: pages.append(r"\clearpage")
        pages.append(r"\subsection*{"+headings[j]+"}")
        pages.append(r"\noindent\resizebox{\linewidth}{!}{\begin{tabular}{@{}rl@{}}")
        for k in list(data)[6*j:6*j+6]:
            s=data[k]
            assert 5*70 < len(s) <= 6*70
            for i in range(6):
                key = "$"+labels[k]+"$" if i==0 else ""
                pages.append(key+r" & \texttt{"+s[70*i:70*i+70]+r"}\\"+("[10pt]" if i==5 else ""))
        pages.append(r"\end{tabular}}\par")
    return "\n".join(pages)+"\n"

def pdf():
    from pypdf import PdfReader
    p=PdfReader(base.parent/"quartic77.pdf")
    pages = [q.extract_text().replace("\u2212","-") for q in p.pages]
    if any("??" in q for q in pages): raise ValueError("Unresolved reference in PDF")
    f=json.loads((base/'center.json').read_text())
    for values,n,text in [(f["v"]+f["y"],4,pages[-5]),(list(data.values()),6,"\n".join(pages[-4:]))]:
        parts = re.findall(r"[-+0-9.e]{40,}",text)
        if ["".join(parts[i:i+n])for i in range(0,len(parts),n)] != values:
            raise ValueError("Input digits in PDF do not agree")
    print(f"All 36 numbers match the {len(p.pages)}-page PDF, with no unresolved references.")

if __name__=="__main__":
    f=base.parent/"paper/integers.tex"
    if "--write" in sys.argv:
        f.write_text(source(),encoding="utf-8",newline="\n")
    if f.read_text(encoding="utf-8")!=source():raise ValueError("Input digits differ from TeX")
    if "--pdf" in sys.argv:pdf()
    print("All 24 integers match the TeX source.")
