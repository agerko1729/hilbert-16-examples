"""Typeset an editable, unsigned draft of the editorial letter."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from inspect_package import *

def letter():
    text=(HERE/'cover-letter.txt').read_text('utf8').strip()
    intro=r"""\documentclass[a4paper,11pt]{article}
\usepackage{geometry,xcolor,hyperref}
\definecolor{ink}{RGB}{19,46,70}
\definecolor{teal}{RGB}{0,89,93}
\geometry{left=32mm,right=32mm,top=28mm,bottom=27mm}
\pagestyle{empty}
\hypersetup{pdftitle={Letter to the editor},pdfauthor={}}
\setlength\parindent{0pt}
\setlength\parskip{1.25em}
\linespread{1.27}
\begin{document}
{\color{teal}\small\bfseries MANUSCRIPT SUBMISSION}\par
{\color{ink}\LARGE A planar quartic with 75 hyperbolic limit cycles}\par
\vspace{3mm}{\color{teal}\hrule height 0.55pt}\vspace{5mm}
"""
    text=text.replace('H(4)','$H(4)$').replace('’',"'").replace('“',chr(96)*2).replace('”',"''")
    text=text.replace('[Corresponding author]\n[Affiliation and email]',
        r'\textit{[Corresponding author]}\newline\textit{[Affiliation and email]}')
    with TemporaryDirectory(dir=TMP/'pdfs') as d:
        p=Path(d)
        (p/'main.tex').write_text(intro+text+'\n\\end{document}\n',encoding='utf8',newline='\n')
        with tex(p) as doc:
            assert len(doc)==1 and 'Dear Editor' in doc[0].get_text()
        run(['pdftoppm','-singlefile','-scale-to','950','-png',str(p/'main.pdf'),str(TMP/'pdfs/letter')],p)
        for ext in ['.tex','.pdf']:
            (A/('cover-letter'+ext)).write_bytes((p/('main'+ext)).read_bytes())
if __name__=="__main__":
    letter()
