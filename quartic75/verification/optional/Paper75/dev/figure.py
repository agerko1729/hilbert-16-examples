"""Draw the explanatory figure from the manuscript's own data."""
import pymupdf as pdf, math, json
from scipy.optimize import brentq
from pathlib import Path
here = Path(__file__).resolve().parent
target=here.parent/'arxiv'
g=json.loads((target/'anc'/'coefficients.json').read_text())['geometry']
p,q,d,t,m=[float(g[k])for k in 'pqdtm']
c,e=(1-t*t)/(1+t*t),2*t/(1+t*t)
def Q(x,y):return 1-x*x-y*y
def K(x,y):return 1-p*(c*x-e*y)**2-q*(e*x+c*y)**2
def f(x,y):return math.log(Q(x,y))+math.log(K(x,y))/m if K(x,y)>0 else -1e5
xm=brentq(lambda x:K(x,-d),-.97,0)
xp=brentq(lambda x:K(x,-d),0,.97)
xt=brentq(lambda x:-x*m*K(x,-d)-Q(x,-d)*(p*c*(c*x+e*d)+q*e*(e*x-c*d)),xm,xp)
ft=f(xt,-d)
doc=pdf.open()
pg=doc.new_page(width=475,height=194)
ink=(.08,.18,.26)
teal=(.03,.40,.39)
red=(.61,.21,.07)
light=(.87,.95,.94)
lt=(.94,.96,.98)
muted=(.36,.43,.47)
def label(x,y,s,col=ink,sz=10,font='helv',justify=0):
    pg.insert_font(fontname='own'+font,fontbuffer=pdf.Font(font).buffer)
    pg.insert_text((x-justify*pdf.get_text_length(s,fontname=font,fontsize=sz),y),s,fontsize=sz,fontname='own'+font,color=col)
def dot(r,col=ink,w=1.95):
    pg.draw_circle(r,w,fill=col,color=(1,1,1),width=.65)
def line(a,b,col=muted,wt=.7,dash=None):
    pg.draw_line(a,b,color=col,width=wt,dashes=dash)
def path(u,col=teal,wt=1.5,fill=None,dash=None):
    pg.draw_polyline(u,color=col,width=wt,fill=fill,closePath=fill is not None,dashes=dash)
def gp(x,y):
    return (100+76*x,105-76*y)
def tick(pt,s):
    x,y=pt
    dot(pt,ink,1.9)
    label(x-4,y+13,'x',ink,11,'tiit')
    label(x+1,y+15,s,ink,8)
label(11,13,"A   Conics in the auxiliary plane",sz=11,font='hebo')
pg.draw_circle((100,105),76,color=ink,fill=lt,width=1.25)
def pt(i):
    U=math.cos(math.pi*i/240)/math.sqrt(p)
    W=math.sin(math.pi*i/240)/math.sqrt(q)
    return gp(c*U+e*W,c*W-e*U)
path([pt(i)for i in range(480)],teal,1.4,light)
line(gp(-1.14,-d),gp(1.15,-d),red,1.1)
label(0,119,'L = 0',red,10,'tiit')
label(159,53,'Q = 0',ink,10,'tiit')
label(89,75,'K = 0',teal,10,'tiit')
tick(gp(xm,-d),'-')
dot(gp(xp,-d), ink);label(176,137,'x',ink,11,'tiit');label(181,139,'+',ink,8)
dot(gp(xt,-d),red)
line((204,24),(204,181),(.86,.89,.9),.8)
label(222,13,"B   Central ovals near the cut",sz=11,font='hebo')
# Only a short piece of each central oval is shown.
def zp(x,y):
    return (340+(x-xt)*1330,128-(y+d)*3800)
def yy(x,k):
    return brentq(lambda y:f(x,y)-ft-k,-.32,-.18)
k=-.004
a=brentq(lambda x:f(x,-d)-ft-k,xm,xt)
b=brentq(lambda x:f(x,-d)-ft-k,xt,xp)
xs=[a+(b-a)*i/100 for i in range(101)]
path([zp(x,yy(x,k)) for x in xs],(.73,.88,.86),.25,(.73,.88,.86))
xs=[xt+.074*(i/100-1) for i in range(201)]
for k,dash,lab,col in [(0.004,None,'s > 0',ink),(0,'[4 2] 0','s = 0',muted),(-.004,None,'s < 0',teal)]:
    pts=[zp(x,yy(x,k)) for x in xs]
    path(pts,col,1.4,dash=dash)
    xx,y=pts[-1]
    label(xx+4,y,lab,col,10,'tiit')
line((224,128),(466,128),red,1)
label(224,144,'L = 0',red,10,'tiit')
for x in [a,b]:
    dot(zp(x,-d),teal)
dot(zp(xt,-d),red)
line((340,133),(340,170),red,.65,'[2 2] 0')
label(340,183,'Tangency',red,10,'helv',.5)
doc.subset_fonts()
from pypdf import PdfWriter
from io import BytesIO
writer=PdfWriter(clone_from=BytesIO(doc.tobytes(deflate=True,garbage=4)))
writer.pdf_header='%PDF-1.5'
writer.write(target/'contours.pdf')
pg.get_pixmap(dpi=150).save(here/'contours.png')
