"""Vector illustration in (x,y). The proof does not use this figure."""
from math import sin,cos,pi,sqrt
from pypdf import PdfWriter
from pypdf.generic import DecodedStreamObject
from pathlib import Path
p,q,c,d=1.0257527,12.5318,.931089,.25762
e=sqrt(1-c*c)
def poly(a,b):
 pts=[]
 for i in range(720):
  t=i*pi/360
  u,w=a*cos(t),b*sin(t)
  pts.append("%.5f %.5f %s"%(120+100*(c*u+e*w),120+100*(c*w-e*u),"l"if i else"m"))
 return "\n".join(pts)+"\nh\n"
c0=poly(1,1)
el=poly(1/sqrt(p),1/sqrt(q))
wall=120-100*d
stream="0.950 0.962 0.979 rg\n"+c0+"f\n0.834 0.93 0.918 rg\n"+el+"f\n"
stream+="q 0 0 240 %.3f re W n\n"%wall+"0.89 0.916 0.95 rg\n"+c0+"f\n0.676 0.852 0.83 rg\n"+el+"f\nQ\n"
stream+="0.11 0.21 0.32 RG 1.4 w\n"+c0+"S\n0.02 0.38 0.38 RG\n"+el+"S\n"
stream+="0.60 0.19 0.04 RG 1.1 w 6 %.3f m 234 %.3f l S\n"%(wall,wall)
wr=PdfWriter()
pg=wr.add_blank_page(240,240)
s=DecodedStreamObject()
s.set_data(stream.encode())
pg.replace_contents(s)
pg.compress_content_streams()
wr.write(Path(__file__).with_name("regions.pdf"))
