"""Check the PDF and prepare contact sheets for visual inspection."""
import sys,subprocess,hashlib
from pathlib import Path
import pymupdf, shutil
from PIL import Image, ImageDraw
folder=Path(__file__).resolve().parents[1]/"tmp"/sys.argv[1]
folder2=folder/"pages"
folder2.mkdir(exist_ok=True)
src=folder/'main.pdf'
with pymupdf.open(src) as d:
    n=len(d)
    urls=set()
    for p in d:
        for id,*args in p.get_fonts(full=True):
            assert d.extract_font(id)[3],(p.number,args)
        assert not ("??" in p.get_text() or "\ufffd" in p.get_text()),p.number
        for link in p.get_links():
            if "uri" in link:urls.add(link["uri"])
        for w in p.get_text("words"):
            x,y,r,s=w[:4]
            assert 20<x<r<p.rect.width-20 and 20<y<s<p.rect.height-20,(p.number,w)
    print("Page count",n,"links",len(urls),"bookmarks",len(d.get_toc()))
    print("All fonts embedded. All text lies within page margins.")
subprocess.run([shutil.which("pdftoppm"),"-r","75","-png",str(src),str(folder2/"p")],check=True)
paths=sorted(folder2.glob("p-?*.png"))
assert len(paths)==n
box=(222,312)
for i in range(0,len(paths),12):
    img=Image.new("RGB",(4*(box[0]+8),3*(box[1]+10)),(212,217,224))
    for j,p in enumerate(paths[i:i+12]):
        with Image.open(p) as im:
            im.thumbnail(box)
            pos=(3+(j%4)*(box[0]+8),5+(j//4)*(box[1]+10))
            img.paste(im,pos)
            ImageDraw.Draw(img).text((pos[0]+2,pos[1]+3),str(i+j+1),fill=(5,50,70))
    img.save(folder2/("grid%d.png"%(1+i//12)))
