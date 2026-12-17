"""Propose enclosures from the final states of the eleven recurrence traces."""
from pathlib import Path
import re


here=Path(__file__).parent
lines=['import RCBox', '', 'namespace EllipseRef']
for tag,first,ub,wb in [('Plus',0,[0,16,26,30,32],[32,13,0]),
                        ('Minus',6,[0,32],[32,16,8,4,0])]:
    index=first
    ep=1<<54216
    for b,coords in [('u',ub),('w',wb)]:
        total=0
        for i,j in zip(coords,coords[1:]):
            data=(here/('RCRun%02d.lean'%index)).read_text('utf-8')
            s=re.findall(r'^def s\d+ : State := ⟨([^⟩]+)⟩',data,re.M)[-1]
            _,_,_,lo,hi,area,_=map(lambda t:int(t.strip(),0),s.split(','))
            assert abs(ep-lo)<=2**1010
            ep=hi
            total+=abs(j-i)*area
            index+=1
        lines.append('def '+b+tag+' : ℤ := '+hex(total//32))
        if b=='u':
            lines.append('def end'+tag+' : ℤ := '+hex(ep))
for b in ('u','w','end'):
    lines.append('def '+b+'Box (i : Bool) := Box.around (if i then '+b+'Plus else '+b+'Minus) (9000*budget)')
lines.append('end EllipseRef')
(here/'RCFinalBox.lean').write_text('\n'.join(lines)+'\n',encoding='utf-8')
