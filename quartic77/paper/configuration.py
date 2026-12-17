"""Rebuild both vector figures for the integer field (ReportLab 4.4.9).

The region diagram uses the geometry of input.json to plotting precision.
Only the nesting, ordering and stability of the individual rings are exact.
"""
import csv
import json
import math
from collections import defaultdict
from pathlib import Path
import reportlab
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen import canvas

here = Path(__file__).resolve().parent
data = here.parent / "verification"
ink, faint = "#162E41", "#82969C"
stable, unstable = "#006574", "#B13F1D"
inside, outside = "#D8ECE9", "#E9EBF7"


def build():
    fonts = Path(reportlab.__file__).resolve().parent / "fonts"
    for name, filename in (("regular","Vera"), ("bold","VeraBd")):
        pdfmetrics.registerFont(TTFont(name, str(fonts / (filename+".ttf"))))
    rings = defaultdict(list)
    with (data / "integer77.csv").open(encoding="ascii", newline="") as f:
        for row in csv.DictReader(f):
            key = row["id"][:2]
            assert row["id"] == f"{key}{1+len(rings[key]):02d}"
            rings[key].append(row)
    assert {k:len(r) for k,r in rings.items()} == {"UC":41,"UB":4,"LB":11,"LC":21}
    z = json.loads((data / "input.json").read_text(encoding="utf-8"))
    w,p,q,d = (int(z[k])/10**410 for k in ("w0","p","q","d"))
    c = canvas.Canvas(str(here/"configuration.pdf"), pagesize=(448,329),
                      invariant=True, initialFontName="regular")
    c.setTitle("Four nests of limit cycles of the quartic with m = 2789")
    c.setAuthor("")

    def label(x,y,s,sz=9.1,bold=False,left=False):
        c.setFont("bold" if bold else "regular",sz)
        c.setFillColor(HexColor(ink))
        (c.drawString if left else c.drawCentredString)(x,y-.35*sz,str(s))

    def line(x1,x2,y,clr=faint,thick=.45,dashed=False):
        c.setLineWidth(thick)
        c.setStrokeColor(HexColor(clr))
        c.setDash([3.3,2.1] if dashed else [])
        c.line(x1,y,x2,y)
        c.setDash([])

    def style(kind):
        c.setLineWidth(.83)
        if kind == "attracting":
            c.setStrokeColor(HexColor(stable))
            c.setDash([])
        elif kind == "repelling":
            c.setStrokeColor(HexColor(unstable))
            c.setDash([2.35,1.3])
        else:
            raise ValueError(kind)

    def nest(tag,x,y,r,step):
        last = None
        for i,row in enumerate(reversed(rings[tag])):
            if i and last != row["family"]:
                r += 4.3
            last = row["family"]
            style(row["stability"])
            c.setFillColor(HexColor(inside if tag[1]=="C" else outside))
            c.circle(x,y,r,fill=int(i==0))
            r += step
        label(x,y,len(rings[tag]),10.5,True)

    label(81,320,"Auxiliary plane",11,True)
    label(311,320,"Nesting and stability",11,True)
    # The ellipse has semiaxes 1/sqrt(p), 1/sqrt(q) in rotated coordinates.
    x,y,R = 81,229,76
    c.setStrokeColor(HexColor(ink))
    c.setLineWidth(.72)
    c.setFillColor(HexColor(outside))
    c.circle(x,y,R,fill=1)
    c.saveState()
    c.translate(x,y)
    c.rotate(-2*math.degrees(math.atan(w)))
    c.setFillColor(HexColor(inside))
    c.setStrokeColor(HexColor(stable))
    c.ellipse(-R/math.sqrt(p),-R/math.sqrt(q),R/math.sqrt(p),R/math.sqrt(q),fill=1)
    c.restoreState()
    line(1,161,y-d*R,ink,.70,True)
    label(29,y-d*R-8,"L = 0",8.6)
    for tag,u,v in [("UC",-.31,.13),("UB",.25,.52),("LB",-.14,-.62),("LC",.645,-.362)]:
        label(x+u*R,y+v*R,tag,8.7,True)

    line(2,160,134,ink,.65)
    for xx,s in [(18,"Nest"),(78,"Outer"),(134,"Inner")]:
        label(xx,124,s,9.4,True)
    line(2,160,114)
    names={"central_divided":"divided","central_whole":"whole",
           "annular":"annular","peak_divided":"peak","peak_whole":"peak"}
    for yy,tag in [(99,"UC"),(76,"UB"),(53,"LB"),(30,"LC")]:
        label(18,yy,tag,9.1,True)
        shapes=[names[r["family"]] for r in rings[tag]]
        for j,family in enumerate(dict.fromkeys(shapes)):
            label(78 if j==0 else 134,yy,str(shapes.count(family))+" "+family)
        if tag=="LC":
            line(130,138,yy,ink,.65)
    line(2,160,15,ink,.65)
    nest("UC",266,215,10.5,1.92)
    nest("UB",403,250,10.5,6.3)
    nest("LB",238,55,10.5,2.9)
    nest("LC",374,55,10.5,2.03)
    line(173,287,115)
    label(310,115,"L = 0")
    line(333,446,115)
    for yy,kind in [(189,"attracting"),(168,"repelling")]:
        style(kind)
        c.line(368,yy,385,yy)
        label(391,yy,kind.title(),9.4,left=True)
    c.showPage()
    c.save()
    contact(w, p, q, d, int(z["xi"])/10**410)


def contact(w, p, q, d, xi):
    """Show the unperturbed central ovals on either side of the contact height."""
    co, si = (1-w*w)/(1+w*w), 2*w/(1+w*w)
    m = 2789
    def height(x,y):
        k = 1-p*(co*x-si*y)**2-q*(si*x+co*y)**2
        if k <= 0:
            return -math.inf
        return math.log1p(-x*x-y*y)+math.log(k)/m

    def oval(f):
        # The height decreases strictly along each radial interval K>0.
        points=[]
        angles=[2*math.pi*j/540 for j in range(540)]
        angles.append(math.atan2(-d,xi)%(2*math.pi))
        for t in sorted(angles):
            u,v = math.cos(t), math.sin(t)
            lo,hi = 0.,1.
            for _ in range(53):
                r = (lo+hi)/2
                if height(r*u,r*v)>f: lo=r
                else: hi=r
            points.append((lo*u,lo*v))
        return points

    c = canvas.Canvas(str(here/"contact.pdf"), pagesize=(448,136),
                      invariant=True, initialFontName="regular")
    c.setTitle("Contact of a central oval with the cut")
    c.setAuthor("")
    R,y = 131,56
    cut = y-R*d
    for x,f,title in [(73,-.255,"Divided oval"),(225,height(xi,-d),"Tangency"),
                      (375,-.035,"Whole oval")]:
        c.setFont("bold",10.5)
        c.setFillColor(HexColor(ink))
        c.drawCentredString(x,124,title)
        points=[(x+R*u,y+R*v) for u,v in oval(f)]
        path=c.beginPath()
        path.moveTo(*points[0])
        for a in points[1:]: path.lineTo(*a)
        path.close()
        c.setFillColor(HexColor(inside))
        c.drawPath(path,stroke=0,fill=1)
        c.setLineWidth(.8)
        c.setStrokeColor(HexColor(ink))
        c.setDash([3.3,2.1])
        c.line(x-70,cut,x+70,cut)
        c.setDash([])
        if title=="Divided oval":
            c.saveState()
            c.clipPath(path,stroke=0,fill=0)
            c.setFillColor(HexColor("#F5E1B9"))
            c.rect(x-71,0,142,cut,stroke=0,fill=1)
            c.setLineWidth(1.3)
            c.line(x-70,cut,x+70,cut)
            c.restoreState()
        c.setLineWidth(1.25)
        c.setStrokeColor(HexColor(ink))
        c.drawPath(path,stroke=1,fill=0)
        if title=="Tangency":
            c.setFillColor(HexColor(ink))
            c.circle(x+R*xi,cut,2.4,stroke=0,fill=1)
        if title=="Whole oval":
            c.setFont("regular",9)
            c.setFillColor(HexColor(ink))
            c.drawRightString(x+68,cut-12,"L = 0")
    c.showPage()
    c.save()


if __name__ == "__main__":
    build()
