"""Two 32-slice stacks with exactly the same four-letter statistics."""
from collections import Counter
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from math import cos, sin, log, cosh, pi

c=canvas.Canvas(str(Path(__file__).with_name("stacks.pdf")),pagesize=(480,224),invariant=1)
ink,faint,muted,teal,red="#163047","#DCE5E8","#425B69","#007163","#AA3E22"
def label(x,y,s,sz=9,clr=ink,align="left",heavy=False):
    c.setFont("Helvetica-Bold" if heavy else "Helvetica",sz)
    c.setFillColor(HexColor(clr))
    {"left":c.drawString,"right":c.drawRightString,"mid":c.drawCentredString}[align](x,y,s)
def line(x,y,b,d,clr=faint,w=.6):
    c.setLineWidth(w)
    c.setStrokeColor(HexColor(clr))
    c.line(x,y,b,d)
def power(w,h):
    a,b,c,d=1.,0.,0.,1.
    for bit in w:
        n=1+int(bit)
        r,s=cos(n*h),sin(n*h)
        a,b,c,d=r*a+s*c/n,r*b+s*d/n,-n*s*a+r*c,-n*s*b+r*d
    return 4/(2+a*a+b*b+c*c+d*d)
wa="0"*4+"10000"*4+"0"*8
wb="0"*4+"1000000"*4
for k in range(1,5):
    assert Counter(wa[i:i+k] for i in range(33-k))==Counter(wb[i:i+k] for i in range(33-k))
assert abs(power(wa,pi/4)-1)<1e-13
assert abs(power(wb,pi/4)-1/cosh(4*log(2))**2)<1e-13
label(0,213,"Same counts for every four-slice pattern",11,ink,heavy=True)
label(479,213,"Index 2 in colour, index 1 in grey",8,muted,"right")
for w,col,y,name in [(wa,teal,188,"A"),(wb,red,169,"B")]:
    label(15,y+3,name,10,col,heavy=True)
    for k,bit in enumerate(w):
        x=40+k*13.75
        c.setFillColor(HexColor(col if bit=="1" else faint))
        c.roundRect(x,y,12.25,14,1,fill=1,stroke=0)
label(0,145,"Transmitted power",11,ink,heavy=True)
label(479,145,"At the centre     A   100%      B   1.55%",9,ink,"right",True)
X=lambda v:40+434*v
Y=lambda v:26+101*v
for a in [0,.25,.5,.75,1.]:
    line(X(0),Y(a),X(1),Y(a))
    label(33,Y(a)-3,str(round(a*100))+"%",8,muted,"right")
for a,t in [(0,"0.15"),(.25,"0.20"),(.5,"0.25"),(.75,"0.30"),(1,"0.35")]:
    label(X(a),13,t,8,muted,("right" if a==1 else "mid"))
label(257,1,"Phase h as a fraction of pi",8,muted,"mid")
c.setDash([2,2])
line(X(.5),Y(0),X(.5),Y(1),muted,.6)
c.setDash([])
for w,col in [(wa,teal),(wb,red)]:
    p=c.beginPath()
    for i in range(1801):
        v=i/1800
        (p.lineTo if i else p.moveTo)(X(v),Y(power(w,pi*(.15+.2*v))))
    c.setStrokeColor(HexColor(col))
    c.setLineWidth(1.6)
    if w==wb: c.setDash([5,2])
    c.drawPath(p)
    c.setDash([])
    c.setFillColor(HexColor(col))
    c.circle(X(.5),Y(power(w,pi/4)),2.7,fill=1,stroke=0)
c.save()
