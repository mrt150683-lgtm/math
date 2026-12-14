from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor as colour
base=Path(__file__).resolve().parent
ink, muted, teal, rust, shade, white = map(colour, ['#102E45','#486073','#006B6D','#B6451C','#E5EEF1','#FFFFFF'])
def txt(x,y,t,sz=10,fill=ink,face="Helvetica"):
    c.setFont(face,sz)
    c.setFillColor(fill)
    c.drawString(x,y,t)

def dot(x,y,r,cl):
    c.setFillColor(cl)
    c.circle(x,y,r,fill=1,stroke=0)

def file(name,h):
    out=canvas.Canvas(str(base/(name+'.pdf')),pagesize=(468,h),invariant=1)
    out.setTitle(name)
    return out

X="00000011000000111111110011111100"
Y="00110101001110101100101011000101"
target=[(0,0),(0,1),(0,2),(1,0),(1,1),(2,0)]
c=file('grid',154)
for x,w,name in [(5,X,'A'),(94,Y,'B')]:
    shift=[(a,b) for a in range(8) for b in range(4) if all(w[4*((a+i)%8)+(b+j)%4]=='1' for i,j in target)]
    assert len(shift)==(1 if name=='A' else 0)
    found={4*((a+i)%8)+(b+j)%4 for a,b in shift for i,j in target}
    txt(x,140,'PATTERN  '+name,9,ink,'Helvetica-Bold')
    for j in range(32):
        xl=x+(j%4)*16
        yl=123-(j//4)*15
        c.setFillColor((rust if j in found else teal) if w[j]=='1' else shade)
        c.rect(xl,yl,14,13,stroke=0,fill=1)
        if j in found:dot(xl+7,yl+6.5,1.7,white)
    txt(x,1,('1 match' if shift else '0 matches'),10,rust if shift else muted,'Helvetica-Bold')
txt(197,140,'SIX MARKED SITES',9,ink,'Helvetica-Bold')
for i in range(3):
    for j in range(3):
        dot(205+16*j,120-16*i,5,rust if (i,j) in target else shade)
txt(272,114,'Slide the six marks across each grid.',10.4)
txt(272,99,'Wrap around both edges. Count a match',10.4)
txt(272,84,'when all six land on occupied sites.',10.4)
c.setStrokeColor(shade)
c.line(197,66,466,66)
txt(197,45,'Every test on up to five sites has the same',12,ink,'Helvetica-Bold')
txt(197,30,'parity on A and B. This sixth site breaks the tie.',12,ink,'Helvetica-Bold')
txt(197,9,'Filled squares are ones. Dots mark the unique match.',9.6,muted)
c.save()
c=file('cost',115)
txt(0,101,'INFORMATION GIVEN',9,muted,'Helvetica-Bold')
txt(192,101,'CHOOSE AFTERWARDS',9,teal,'Helvetica-Bold')
txt(340,101,'FIX IN ADVANCE',9,rust,'Helvetica-Bold')
for i,(t,j,k) in enumerate([('Pairs',2,6),('Pairs, adjacent probes',2,7),('Pairs and six-bit windows',1,4),('Both, adjacent probes',1,6)]):
    y=82-23*i
    txt(0,y-4,t,10.5,ink,'Helvetica')
    for origin,count,hue in [(192,j,teal),(340,k,rust)]:
        for l in range(count):
            c.setFillColor(hue)
            c.rect(origin+12*l,y-5,9,10,fill=1,stroke=0)
        txt(origin+12*count+4,y-4,str(count),11,hue,'Helvetica-Bold')
c.save()
