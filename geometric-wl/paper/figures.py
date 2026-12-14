"""Regenerate the two vector figures with ReportLab. Optional for TeX builds."""
from pathlib import Path
from math import sqrt, cos, sin, pi
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

base = Path(__file__).resolve().parent
ink, teal, rust, light, grey = [HexColor(v) for v in
    ("#142f46", "#00756d", "#bf4623", "#c8d5dc", "#647884")]


def sheet(name, width, height):
    c = Canvas(str(base / (name + ".pdf")), pagesize=(width, height), invariant=1)
    c.setTitle(name)
    c.setAuthor("")
    c.setLineJoin(1)
    return c


def line(c, a, b, col, w=1.1, dash=()):
    c.setStrokeColor(col)
    c.setLineWidth(w)
    c.setDash(dash)
    c.line(*a, *b)
    c.setDash()


def text(c, x, y, s, col=ink, size=10, font="Helvetica"):
    c.setFont(font, size)
    c.setFillColor(col)
    c.drawCentredString(x, y, s)


def dot(c, x, y, col, size=2.5):
    c.setFillColor(col)
    c.circle(x, y, size, fill=1, stroke=0)


def ten():
    c = sheet("ten", 450, 172)
    for target, cx in enumerate([116, 334]):
        cy = 93
        for r, residue, period in [(2,0,6), (6,0,4), (4*sqrt(3),1,4), (2*sqrt(3),1-2*target,6)]:
            c.setLineWidth(.48)
            c.setStrokeColor(light)
            c.circle(cx, cy, 10*r)
            group = [(cx+10*r*cos(j*pi/6), cy+10*r*sin(j*pi/6))
                     for j in range(residue, 12 if residue >= 0 else 11, period)]
            assert len(group) == 12//period
            emph = period == 6 and residue != 0
            for a,b in zip(group,group[1:]+group[:1]):
                line(c, a,b, rust if emph else light, 1.7 if emph else .7)
            for x,y in group:
                dot(c,x,y,rust if emph else teal,3.4 if emph else 3)
        dot(c,cx,cy,ink,1.2)
        text(c,cx,4,"T" if target else "S",size=12,font="Times-Italic")
    c.save()


def corners():
    c = sheet("corners", 450, 139)
    def ray(deg):
        return (76*cos(deg*pi/180), 76*sin(deg*pi/180))
    def add(p,q):
        return (p[0]+q[0],p[1]+q[1])
    p,q,r = map(ray, [121,85,44])
    y = (66,35)
    x, xp = add(y,r), add(y,q)
    yp = (x[0]-p[0],x[1]-p[1])
    line(c,(28,59),(195,59),grey,.7,(3,2))
    for a,b in [(x,y),(x,yp),(xp,y)]:
        line(c,a,b,teal,1.7)
    line(c,xp,yp,rust,1.8,(4,2))
    for a,label,dx,dy in [(x,'x',6,5),(xp,"x'",-3,7),(y,'Ry',-9,-13),(yp,"Ry'",13,-2)]:
        dot(c,*a,ink)
        text(c,a[0]+dx,a[1]+dy,label,font="Times-Italic",size=12)
    # In height-one coordinates a great-circle segment becomes a straight
    # line. The vertical dashed line is the separator. This is a schematic.
    x, y, xp, yp = (272,101),(403,78),(286,39),(388,28)
    line(c,(337,18),(337,125),grey,.8,(3,2))
    for a,b in [(x,y),(x,yp),(xp,y)]:
        line(c,a,b,teal,1.6)
        dot(c,337,a[1]+(b[1]-a[1])*(337-a[0])/(b[0]-a[0]),rust,2.7)
    line(c,xp,yp,rust,1.65,(4,2))
    for a,label,dx,dy in [(x,'x',-7,6),(xp,"x'",-10,-3),(y,'y',8,4),(yp,"y'",11,0)]:
        dot(c,*a,ink)
        text(c,a[0]+dx,a[1]+dy,label,font="Times-Italic",size=12)
    text(c,110,2,"Plane   /   longer fourth edge",size=9.6,font="Helvetica-Bold")
    text(c,338,2,"Sphere   /   projected crossings",size=9.6,font="Helvetica-Bold")
    c.save()


if __name__ == "__main__":
    ten()
    corners()
