"""Typeset the preprint and draw the figures from the definitions.
Tested on Windows using Python 3.12 and reportlab 4.4.9. See README for fonts.
"""
from pathlib import Path
from os import environ
from math import sqrt
from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4
from reportlab.lib.styles import ParagraphStyle
from reportlab.platypus import Paragraph

HERE=Path(__file__).resolve().parent
F=Path(environ.get("CRYSTAL_FONTS","C:/Windows/Fonts"))
for key,filename in [('Body','cambria.ttc'),('BI','cambriai.ttf'),('BB','cambriab.ttf'),
                     ('BBI','cambriaz.ttf'),('UI','segoeui.ttf'),('UIM','seguisb.ttf'),
                     ('UIB','segoeuib.ttf'),('Mono','consola.ttf')]:
    fm.registerFont(TTFont(key,str(F/filename)))
fm.registerFontFamily("Body",normal="Body",italic="BI",bold="BB",boldItalic="BBI")
W,H=A4
X=50
R=W-X
A=R-X
ink,muted,teal,orange,grey,shade,soft,black=[HexColor('#'+v) for v in
 ('132B40','455C70','00695F','AD471D','C4D2D5','E9F4F1','F1F4F6','172B37')]
out=HERE
out.mkdir(parents=True,exist_ok=True)
pdf=canvas.Canvas(str(out/'crystal-transport.pdf'),pagesize=A4,pageCompression=1,invariant=1)
transcript=[]
def record(s):
    import html,re
    s=s.replace('<super>','^(').replace('</super>',')').replace('<sub>','_(').replace('</sub>',')')
    transcript.append(html.unescape(re.sub(r'<(?:/?(?:i|b|sub|super|a)|a [^>]+)>','',s.replace('<br/>',' '))))
pdf.setTitle('Identical shape counts through seven points and exponentially different conductance')
pdf.setAuthor('@quantum_states')
pdf.setSubject('Periodic point sets and Gaussian resistor networks')
page=0
y=0
def text(x,b,s,font='UI',sz=10,col=ink,align=0):
    pdf.setFont(font,sz)
    pdf.setFillColor(col)
    [pdf.drawString,pdf.drawCentredString,pdf.drawRightString][align](x,b,s)
def line(x1,b1,x2,b2,col=grey,lw=.6):
    pdf.setStrokeColor(col);pdf.setLineWidth(lw);pdf.line(x1,b1,x2,b2)
def box(x,b,w,h,c):
    pdf.setFillColor(c);pdf.rect(x,b,w,h,fill=1,stroke=0)
def begin(section):
    global page,y
    page+=1
    record('## Page '+str(page)+' | '+section)
    text(X,H-38,'PERIODIC GEOMETRY    /    TRANSPORT', 'UIB',8.4,teal)
    text(R,H-38,section.upper(),'UIM',8.4,muted,2)
    line(X,H-48,R,H-48,teal,1)
    y=H-65
def end():
    print("page",page,"final text baseline or margin",round(y,1))
    assert y>=50, (page,y)
    line(X,40,R,40)
    text(X,24,'@quantum_states     /     PREPRINT     /     14 DEC 2026','UIM',8,muted)
    text(R,24,f'{page}   /   9','UIM',8.5,ink,2)
    pdf.showPage()
def para(s,sz=11.55,ld=15.0,gap=8,font='Body',col=black,indent=0,width=None,align=0):
    global y
    record(s)
    if page in (2,3,5,6,7,8,9) and font=='Body' and sz>=11 and ld==15: ld=15.85
    p=Paragraph(s,ParagraphStyle('p',fontName=font,fontSize=sz,leading=ld,
        textColor=col,alignment=align,splitLongWords=False,allowWidows=0,allowOrphans=0))
    w,h=p.wrap(width or A-indent,900)
    p.drawOn(pdf,X+indent,y-h)
    y-=h+gap
def heading(s):
    global y
    record('### '+s)
    assert fm.stringWidth(s,'BB',21)<A, s
    text(X,y-19,s,'BB',21,ink);y-=34
def sub(s):
    global y
    record('#### '+s)
    y-=3
    text(X,y-12,s,'UIM',12,teal)
    y-=19
def eq(s,gap=9,sz=13.0):
    para(s,sz,sz+4,gap,'Body',ink,align=1)
def small(s,gap=8):
    para(s,9.7,12.8,gap,'Body',muted)
def call(s,h=43):
    global y
    y0=y
    box(X,y-h,A,h,shade);box(X,y-h,2.6,h,teal)
    y-=9
    para(s,12.8,17,0,'Body',ink,13,A-26,1)
    assert y>=y0-h+1
    y=y0-h-11
def tab(rows,xs,ht=21,head=True,size=10.8):
    global y
    transcript.append('\n'.join(['| '+' | '.join(rows[0])+' |','|'+'---|'*len(rows[0])]+['| '+' | '.join(row)+' |' for row in rows[1:]]))
    for i,row in enumerate(rows):
        if not i and head:box(X,y-ht,A,ht,shade)
        elif i%2==0:box(X,y-ht,A,ht,soft)
        for pos,s in zip(xs,row):
            f='UIM' if not i and head else 'Body'
            width=fm.stringWidth(s,f,size if f=='Body' else size-1)
            idx=xs.index(pos)
            assert pos+width < (xs[idx+1] if idx<len(xs)-1 else A)+.5,(s,pos,width)
            text(X+pos,y-ht*.69,s,f,size if f=='Body' else size-1,teal if f=='UIM' else ink)
        y-=ht
    line(X,y,R,y);y-=10


from itertools import product
from reportlab.lib.colors import white
from html import unescape
M={0,1,2,4,5,9}
def member(s,a,b):
    if (a+b)%3: return False
    i,j=(2*b-7*a)//3,a
    return (i//2 if i%2==0 else (s*j-1)//2)%12 in M

def dot(a,b,r,c,stroke=None):
    pdf.setFillColor(c)
    if stroke: pdf.setLineWidth(.8);pdf.setStrokeColor(stroke)
    pdf.circle(a,b,r,stroke=int(bool(stroke)),fill=1)

def cut(a,b):
    k,x=divmod(a,24);t=(b-12*k)%36
    return k+int(x>=20 or x==14 and t in {25,28} or x==16 and t in {23,26,32,35}
        or x==18 and t in {3,6,27,30,33} or x==19 and t not in {17,20})

def networks():
    global y
    path=[(10,35),(12,33),(13,32),(15,33),(16,32),(15,30),(14,28),(15,27),(16,26),
          (18,27),(19,26),(20,25),(21,24),(23,25),(24,24),(26,25),(28,26),(29,28),
          (28,29),(29,31),(28,32),(29,34),(30,36),(29,37),(28,38),(29,40),(28,41),
          (29,43),(30,45),(32,46),(34,47)]
    w=(A-12)/2
    mult=w/30
    h=29*mult
    for idx,sgn in enumerate([1,-1]):
        ox=X+idx*(w+12)
        text(ox,y-11,('S    Separated strips','Q    A path across one period')[idx],'UIM',10,ink)
        by=y-19-h
        def pos(a,b):return ox+(a-7)*mult,by+(b-21)*mult
        box(ox,by,w,h,soft)
        pdf.saveState()
        clip=pdf.beginPath();clip.rect(ox,by,w,h);pdf.clipPath(clip,stroke=0)
        points=[(a,b) for a,b in product(range(4,41),range(18,54)) if member(sgn,a,b)]
        def color(a,b):
            if idx: return HexColor('#859CA6')
            return [teal,orange][cut(a,b)%2]
        for a,b in points:
            for d,t in [(1,-1),(1,2),(2,-2),(2,1)]:
                if member(sgn,a+d,b+t):
                    if not idx:assert cut(a,b)==cut(a+d,b+t)
                    line(*pos(a,b),*pos(a+d,b+t),color(a,b),.69)
        for a,b in points:dot(*pos(a,b),1.66,color(a,b))
        if idx:
            for p,q in zip(path,path[1:]):
                assert member(-1,*p) and member(-1,*q) and sum((a-b)**2 for a,b in zip(p,q))<=8
                line(*pos(*p),*pos(*q),teal,2.2)
            for p in path:dot(*pos(*p),2.25,teal)
            for p in [path[0],path[-1]]:dot(*pos(*p),3.7,orange,white)
        pdf.restoreState()
    y-=h+28

octet=[(0,0),(-1,1),(1,2),(-2,-4),(-4,-2),(-3,-3),(4,-1),(3,3)]
def witness_plot():
    global y
    w=205; h=184
    box(X,y-h,w,h,soft)
    def pos(p):return X+102+19*p[0],y-82+19*p[1]
    for a,b in product(range(-5,6),range(-5,5)):
        if (a+b)%3==0:dot(*pos((a,b)),1,HexColor('#C0CFD4'))
    for i,p in enumerate(octet):
        assert member(1,p[0]+5,p[1]+25)
        for j,q in enumerate(octet[:i]):
            line(*pos(p),*pos(q),HexColor('#B5CBC8'),.45)
    for i,j in [(0,1),(1,2),(2,0)]:line(*pos(octet[i]),*pos(octet[j]),orange,1.45)
    for i,p in enumerate(octet):
        a,b=pos(p);dot(a,b,6.35,orange if i<3 else teal)
        text(a,b-2.95,str(i),'UIB',8,white,1)
    x0=X+w+13
    text(x0,y-12,'Point','UIM',9,teal)
    text(x0+62,y-12,'Displacement','UIM',9,teal)
    text(R-8,y-12,'Row sum','UIM',9,teal,2)
    line(x0,y-18,R,y-18)
    for i,(a,b) in enumerate(octet):
        z=y-32-i*19.6
        text(x0+8,z,str(i),'UIM',10,orange if i<3 else ink)
        text(x0+62,z,f'({a}, {b})'.replace('-','−'),'Body',11.3)
        text(R-8,z,str(sum((a-c)**2+(b-d)**2 for c,d in octet)),'Body',11.3,ink,2)
    line(x0,y-h,R,y-h)
    record('Figure 2. The numbered octet has relative coordinates '+str(octet)+'. Its squared-distance row sums are 100, 120, 160, 220, 228, 208, 244 and 280.')
    y-=h+9

begin('Preprint    /    revision 2')
para('Identical shape counts through seven points<br/>and exponentially different conductance',23.55,27,10,'BB',ink)
para('@quantum_states   ·   14 December 2026',10.2,12.3,8,'UIM',teal)
para('<b>Abstract.</b> Two periodic planar point sets agree on the number of copies of every Euclidean shape with at most seven points, at every scale. An eight-point shape occurs once per cell in one and never in the other. A single site matching preserves all neighbour distance lists, and the directed two- and three-point correlations agree. Yet the two networks conduct at exponentially different rates under the same positive distance law.',11.95,15.7,9)
sub('Theorem 1    /    Seven points and transport')
para('Let S and Q be the sets of Section 1, each with 144 sites per cell. For every shape on at most seven points the copy counts per cell agree. The octet in Section 3 separates them. Their bridge lengths are 3 and √8 respectively. Give every pair of sites at distance <i>r</i> the conductance exp(−β<i>r</i>²). For unit voltage rise along (24, 12) and zero rise along (0, 36), let <i>K</i> be the infimum of dissipated power per cell. Then')
call('K<sub>Q</sub> / K<sub>S</sub>  ∼  (1/8) exp(β)     as β → ∞.',38)
para('Both conductances vanish as β grows. Their ratio exceeds two billion at exp(−β) = 2<super>−34</super>. The finite example uses an ideal network with very small absolute conductances.',11.45,14.6,7)
networks()
small('<b>Figure 1.</b> Equal windows at radius √8. In S the colours distinguish adjacent values of a trial potential with zero drop on every displayed edge. In Q the highlighted walk joins (10, 35) to (34, 47). Both windows use the same distance scale. Crossings add no vertices.',8)
para('<b>Scope.</b> Shape counts pool all locations. They do not record which shapes meet at a site. The conductance result concerns a mathematical model of identical sites. The construction builds on partial reflection for cyclic configurations [7]. No experimental material is assumed.',10.7,13.8,0)
end()

begin('Geometry    /    the common cell')
heading('1   Two layers in an oblique lattice')
para('A configuration is a locally finite set of points. We count copies of any fixed finite Euclidean shape modulo simultaneous translation by the common period lattice. Each copy is an unordered subset. Congruence permits translations, rotations and reflections. A copy may cross any number of cell boundaries.')
sub('1.1   Construction')
eq('e = (0, 3),      f = (2, 7),      w = (e + f)/2 = (1, 5),      A = {0, 1, 2, 4, 5, 9}  mod 12.')
para('Take all integers <i>i</i>, <i>j</i>. In the first layer retain a point according to <i>i</i>. In the second use <i>j</i>.')
eq('E = {<i>i</i>e + <i>j</i>f  |  <i>i</i> mod 12 ∈ A},      O = {w + <i>i</i>e + <i>j</i>f  |  <i>j</i> mod 12 ∈ A}.')
call('S = E ∪ O,                      Q = E ∪ (−O).',37)
para('The period lattice is generated by 12e and 12f, equivalently by <i>a</i> = (24, 12) and <i>b</i> = (0, 36). Indeed 12e = <i>b</i> and 12f = <i>a</i> + 2<i>b</i>. In the rectangle [0, 24) × [0, 36) each layer contributes 6 · 12 = 72 sites. A horizontal wrap changes the vertical coordinate by 12.')
para('The layers contribute independent choices in the two lattice directions. A reversal in one layer will change how the layers join without changing the counts of small shapes. The skew angle is important, since the coordinate change that pairs sites need not be a Euclidean isometry.')
sub('1.2   Coordinates and occupied residues')
para('Write a point as (<i>u</i>e + <i>v</i>f)/2, where <i>u</i> and <i>v</i> are integers of the same parity. This gives the entire lattice L of integer points with <i>x</i> + <i>y</i> divisible by 3. The inverse formulas are')
eq('(<i>x</i>, <i>y</i>) = (<i>v</i>, (3<i>u</i> + 7<i>v</i>)/2),                 (<i>u</i>, <i>v</i>) = ((2<i>y</i> − 7<i>x</i>)/3, <i>x</i>).')
para('Both doubled indices are taken modulo 24 in the cell. In the following table the membership tests in A are taken modulo 12.')
tab([['Index parity','S','Q'],['Even','u/2 ∈ A','u/2 ∈ A'],['Odd','(v − 1)/2 ∈ A','(−v − 1)/2 ∈ A']], [12,149,326],21)
sub('1.3   Each site has a partner')
para('Pair (<i>u</i>, <i>v</i>) with (<i>u</i>, −<i>v</i>). The table shows that this is an involution between the motifs. At a fixed pair of opposite physical offsets ±<i>z</i> in L, both targets have the same parity. For even targets their two occupancies are preserved in order. For odd targets they exchange. In either case the total at that pair of offsets agrees.')
para('Sum over the opposite pairs in each nonzero distance shell. This matches every rooted distance list in the infinite plane with ties, hence the first-order pointwise distance distribution for every prefix [5]. The matching is independent of the shell and need not preserve distances between matched sites.',11.35,14.6,0)
end()


begin('Shape frequencies    /    the proof')
heading('2   Why seven points cannot distinguish the sets')
sub('2.1   Reversal in one layer')
para('For a list L of offsets modulo 12 let <i>c</i>(L) count the residues <i>a</i> such that <i>a</i> + <i>d</i> belongs to A for every <i>d</i> in L. Adding a common shift to the list preserves the count. The empty list has count 12.')
call('<i>c</i>(L) = <i>c</i>(−L)       whenever L has at most three entries.',37)
para('<i>Proof.</i> Put <i>g</i>(<i>a</i>) = 2 · 1<sub>A</sub>(<i>a</i>) − 1. The translate A + 6 is the complement of A, so <i>g</i>(<i>a</i> + 6) = −<i>g</i>(<i>a</i>). Expand the product of the factors (1 + <i>g</i>(<i>a</i> + <i>d</i>))/2 and sum over <i>a</i>. Terms with an odd number of <i>g</i> factors cancel in pairs. Only the constant and two-factor terms remain. Each two-factor sum is invariant under negating the offsets, since shifting the summation variable exchanges the two factors. Repeated entries cause no problem.')
para('For example, take the two offsets <i>u</i> and <i>v</i>. Replacing <i>a</i> by <i>a</i> + <i>u</i> + <i>v</i> in the reversed test sends the two arguments to <i>a</i> + <i>v</i> and <i>a</i> + <i>u</i>. This is the only nonconstant case left in the expansion.')
sub('2.2   One factor must be small')
para('Let D be a list of physical displacements from a distinguished first point, including the zero displacement. Write <i>C</i><sub>U</sub>(D) for the number of placements with that first point in the cell of U. A displacement outside the lattice in Section 1.2 gives zero in both sets. For each remaining displacement use doubled indices (<i>h</i>, <i>k</i>).')
para('Fix the first point’s parity <i>r</i> ∈ {0, 1}. Its indices are (2<i>a</i> + <i>r</i>, 2<i>b</i> + <i>r</i>), with independent residues <i>a</i>, <i>b</i> modulo 12. For an even target put (<i>r</i> + <i>h</i>)/2 in a list I. For an odd target put (<i>r</i> + <i>k</i> − 1)/2 in a list J. In S these are exactly the tests on <i>a</i> and <i>b</i>. In Q the odd test instead uses −<i>b</i> − 1 with offsets −J.')
para('Turning D by 180° changes I to <i>r</i> − I and J to <i>r</i> − 1 − J, with the same partition. Drop the common shifts. This gives the following counts for the fixed parity.')
tab([['Placements','D','Half-turn −D'],['S','c(I) c(J)','c(−I) c(−J)'],['Q','c(I) c(−J)','c(−I) c(J)']], [12,178,332],20)
para('Subtracting the row totals gives (<i>c</i>(I) − <i>c</i>(−I))(<i>c</i>(J) − <i>c</i>(−J)). If D contains at most seven entries, one list has at most three. Its factor vanishes. Sum over the two parities to get')
eq('C<sub>S</sub>(D) + C<sub>S</sub>(−D) = C<sub>Q</sub>(D) + C<sub>Q</sub>(−D).',8)
para('<b>Directed data.</b> Through three entries both lists are small, so the columns of the table also agree separately. This proves directed triple and pair equality. For equal point scatterers under ideal single scattering, expansion of |∑<sub>p</sub> exp(2πi <i>k</i> · <i>p</i>)|² over cell sites gives equal Bragg intensities at every reciprocal vector <i>k</i>.',11.1,14.2,0)
end()

begin('Shape frequencies    /    sharpness')
heading('3   The first separating shape')
sub('3.1   From half-turns to all Euclidean placements')
para('Fix an ordered squared-distance matrix. With the first point at the origin there are finitely many realisations in our lattice, since the first row bounds each coordinate. This list is closed under a half-turn. Sum the last identity of Section 2 over the list and divide by two. This counts every ordered placement with the given matrix exactly once per cell.')
para('Equal distance matrices give congruent labelled configurations by polarisation. Indeed the anchored Gram matrix fixes an isometry on the span, which extends orthogonally to the plane. For any fixed shape, each unordered copy permits the same number of labellings that realise its matrix. Divide by this number to obtain the claimed equality of shape counts through seven points.')
sub('3.2   An octet with one copy versus none')
witness_plot()
small('<b>Figure 2.</b> The eight relative positions. The highlighted triangle fixes the frame up to four choices. The table gives the sum of squared distances from each point to the other seven.',9)
para('The distinct row sums make the labelling unique. The vector to point 1 has squared length 2. In the lattice <i>x</i> + <i>y</i> ≡ 0 mod 3 it must be ±(−1, 1). For each sign, the vector to point 2 has squared length 5 and dot product 1 with the first vector. This leaves two choices. Distances to the three noncollinear points fix all remaining positions.')
para('The resulting frames are the displayed list D, −D, the coordinate exchange of D, and its negative. For each frame test the 288 possible first sites of the ambient lattice modulo the cell using the membership table in Section 1.2.')
tab([['First site','D','−D','Exchange','Negative exchange'],['S','(5, 25)','none','none','none'],['Q','none','none','none','none']], [10,88,158,230,335],19)
para('The unique first site has doubled indices (5, 5). This proves sharpness for this pair. It says nothing about whether eight points determine every periodic set.',11.2,14.4,5)
para('<b>What pooling loses.</b> Count triangles at each site with all three squared sides at most 17. Exactly four sites in S see eight such triangles, compared with six sites in Q. Thus matching the complete triangle list at every site would impose a stronger condition. The accompanying integer check enumerates these triangles.',10.95,14.2,0)
end()

begin('Connectivity    /    finite certificates')
heading('4   Where horizontal travel first becomes possible')
para('The bridge length is the least radius at which the infinite graph of all pairs within that radius is connected [6]. To work on one cell we keep both the endpoint and its period translation. A connected cell quotient alone would leave the question open.')
sub('4.1   Every short bond')
para('Orient each edge by a displacement (<i>d</i>, <i>t</i>) with <i>d</i> positive or with <i>d</i> zero and <i>t</i> positive. Retain a starting point in the common rectangle. Reduce an endpoint (<i>x</i>, <i>y</i>) by subtracting <i>k</i> = ⌊<i>x</i>/24⌋ copies of (24, 12), then reduce <i>y</i> − 12<i>k</i> modulo 36. The integer <i>k</i> is the horizontal winding contribution. Vertical bonds can have nonzero drop.')
para('The displacement satisfies <i>d</i> + <i>t</i> ≡ 0 mod 3. Testing the possibilities through squared length 9 and counting occupied endpoints gives the same table for S and Q.')
tab([['Squared length n','Allowed displacements','Bonds per cell'],['2','(1, −1)','72'],['5','(1, 2), (2, 1)','132'],['8','(2, −2)','72'],['9','(0, 3), (3, 0)','180']], [10,160,367],20)
sub('4.2   A potential obstruction and a path certificate')
para('Set <i>m</i><sub>S</sub> = 9 and <i>m</i><sub>Q</sub> = 8. Assign cell voltage 1 at the following sites, 0 elsewhere. Add one for each horizontal period outside the cell. The table uses representatives in [0, 24) × [0, 36).')
tab([['Network','Column x','Heights y assigned voltage 1'],['S','20 to 23','all occupied heights'],['','14, 16','14 at {25, 28} and 16 at {23, 26, 32, 35}'],['','18, 19','18 at {3, 6, 27, 30, 33} and 19 except {17, 20}'],['Q','12 to 23','all occupied heights'],['','8, 10','8 at {4, 7} and 10 at {2, 5, 11, 14}']], [10,91,171],19)
para('Evaluation on the list above gives zero drop on all edges with <i>n</i> &lt; <i>m</i>. At <i>n</i> = <i>m</i> exactly eight edges in S and one in Q have drop ±1, the others zero. Hence no shorter walk can cross a horizontal period between equivalent sites.')
para('At the threshold the quotient graph is connected. A breadth-first tree gives a cycle of winding (0, 1) by adjoining a non-tree edge. Each nonzero-drop edge also closes by a path of strictly shorter edges in the quotient. Its cycle has horizontal winding ±1, since all return drops vanish. These two windings generate the full period lattice. Lifting the walks proves that the bridge lengths are 3 for S and √8 for Q.',11.35,14.6,7)
small('These finite checks are reproducible with checks/verify_seven.py. The option --paths prints the lifted cycles, including the walk drawn in Figure 1. A second checker uses a rectangular cell with three times the area.',0)
end()


begin('Transport    /    proof of Theorem 1')
heading('5   The conductance ratio')
para('Put <i>q</i> = exp(−β). A voltage V increases by one along <i>a</i> and is unchanged along <i>b</i>. For each oriented representative <i>e</i> of an unordered bond, write Δ<sub>e</sub> for the terminal voltage minus the initial voltage and <i>n</i><sub>e</sub> for its squared length. This fixes the transverse voltage rise, with no constraint on transverse current. The cell conductance is')
eq('K = inf<sub>V</sub> ∑<sub>e</sub> exp(−β<i>n</i><sub>e</sub>) Δ<sub>e</sub>².')
para('All distinct pairs are included. At fixed cell voltages the drop grows at most linearly in distance, so the series converges for 0 &lt; <i>q</i> &lt; 1. Nonnegativity means that bounding all shell partial sums at one voltage is equivalent to bounding its full power. Taking the infimum of such bounds gives K.')
sub('5.1   Currents for the lower bound')
para('For each exceptional edge of Section 4 send its signed trial drop as current around its cycle. Add the currents before squaring. This circulation <i>j</i> is balanced at every site, so ∑ <i>j</i><sub>e</sub> Δ<sub>e</sub> equals its horizontal winding <i>h</i> at every admissible voltage. The certified squared currents are')
tab([['Network','m','h','n = 2','n = 5','n = 8','n = 9','Sum below m'],['S','9','8','84','202','168','8','454'],['Q','8','1','13','16','1','0','29']], [9,81,119,156,216,278,337,391],21)
para('On bonds with <i>n</i> ≤ <i>m</i> use the scaled resistance <i>R</i> = <i>q</i><super>m−n</super>. Completing a square gives Δ²/<i>R</i> ≥ 2<i>j</i>Δ − <i>Rj</i>². The critical squared-current sum is <i>h</i>, and shorter bonds have <i>R</i> ≤ <i>q</i>. Dropping the nonnegative tail gives K/<i>q</i><super>m</super> ≥ <i>h</i> − <i>Bq</i>, where <i>B</i> is the last column.')
para('To see the winding identity, write each drop as the difference of two cell voltages plus the integer horizontal wrap. Balance cancels every cell voltage in the sum. An exceptional edge with drop −1 carries the reversed cycle current, so it contributes +1 to the total winding just like an edge with drop +1.')
sub('5.2   Trial voltages for the upper bound')
para('Through the critical shell, the trial power divided by <i>q</i><super>m</super> equals <i>h</i>. For <i>n</i> &gt; <i>m</i> the drop has magnitude at most <i>n</i> + 1. There are at most 864(<i>n</i> + 1)(2<i>n</i> + 1) candidate triples of cell origin, horizontal offset and signed vertical offset. The scaled shell contribution is at most 1728(<i>n</i> + 1)<super>4</super><i>q</i><super>n−m</super>.')
para('For 0 &lt; <i>q</i> ≤ 1/32 the ratio of successive majorants is at most 16<i>q</i> ≤ 1/2. Twice the first term is bounded by 3456 · 11<super>4</super><i>q</i> ≤ <i>Cq</i>, with <i>C</i> = 60,000,000. Consequently')
call('8 − 454<i>q</i>   ≤   K<sub>S</sub> / <i>q</i><super>9</super>   ≤   8 + <i>Cq</i><br/>1 − 29<i>q</i>   ≤   K<sub>Q</sub> / <i>q</i><super>8</super>   ≤   1 + <i>Cq</i>.',56)
para('The squeeze proves Theorem 1. For <i>q</i> ≤ 1/1024 the scaled denominator is at least 7. Subtraction and division give |<i>q</i>K<sub>Q</sub>/K<sub>S</sub> − 1/8| ≤ 10<super>7</super><i>q</i>. At <i>q</i> = 2<super>−34</super> the ratio is at least 2<super>31</super> − 10<super>7</super> = 2,137,483,648. These uniform bounds are deliberately coarse.',11.25,14.6,0)
end()

begin('Consequences    /    scope and comparison')
heading('6   What the data determine')
sub('6.1   Any predictor using only these data faces an obstruction')
para('Suppose a rule sees every pooled shape count through seven points, the full distribution of radial lists at individual sites, all directed triples, the period lattice and β. It must return the same estimate for S and Q. If its positive estimate is within a multiplicative factor <i>F</i> of each conductance, their ratio is at most <i>F</i>². Thus no finite uniform factor is possible. At the parameter in Section 5 at least one estimate is wrong by a factor greater than 46,000.')
para('This conclusion allows the rule to know the distance law. It does not cover a rule given the full labelled distance matrix of the entire network or the lists of higher-order shapes grouped by centre. Even the eight-site example in Section 3 separates the two inputs.')
para('Equivalently one may fix the law exp(−<i>r</i>²) and dilate both sets and their periods by √β. At each scale the two inputs still agree, since every shape, shell and directed offset is rescaled in both sets. The obstruction then ranges over different length scales at a single fixed law.')
sub('6.2   Other radial laws')
para('Let <i>g</i><sub>β</sub>(<i>r</i>) = exp(−βφ(<i>r</i>)), with φ strictly increasing and φ(<i>r</i>) ≥ <i>c</i> log <i>r</i> eventually for some <i>c</i> &gt; 0. For either network set <i>r</i><sub>*</sub> = √<i>m</i>. Divide the energy by <i>g</i><sub>β</sub>(<i>r</i><sub>*</sub>). The scaled resistances on the finitely many shorter flow edges tend to zero. The critical terms remain unchanged.')
para('Each longer trial term tends to zero. Fix β<sub>0</sub> with β<sub>0</sub><i>c</i> &gt; 4. For β ≥ β<sub>0</sub> the scaled tail is dominated termwise by the one at β<sub>0</sub>. This is summable since there are O(<i>r</i>) lattice offsets in a unit annulus and trial drops are O(1 + <i>r</i>). Dominated convergence and the same current bound give')
eq('K<sub>Q</sub> / K<sub>S</sub>  ∼  (1/8) exp{β[φ(3) − φ(√8)]}.')
para('For the exponential hopping law exp(−2<i>r</i>/ξ) this becomes (1/8) exp{2(3 − √8)/ξ} as ξ decreases to zero. The controlling threshold is the first nonzero horizontal winding. Its equality with full connectivity was checked separately for each example. For example, the rectangular grid ℤ × 2ℤ winds horizontally at radius 1 and first connects at radius 2.')
sub('6.3   How the construction relates to earlier work')
para('Domina and Ceriotti [7, Supplement S1] combine partially reflected cyclic patterns and give finite configurations with agreement through seven points, including a ring with 9,912 occupied positions. Their order-addition argument is the principal precedent for Section 2. Our example puts two copies of a 12-residue pattern on independent oblique coordinates. This removes the requirement in their cyclic product construction that the two module sizes be coprime. Half-turn counts then agree in an infinite plane in which every site contributes to the resistor network.')
para('Deng and Moody [8, 9] treat directed correlations in model sets, including weighted examples through fifth order. Those are stronger directional tests at those orders. We establish directed equality through three and congruence counts through seven for unweighted sites. This paper makes no priority claim.',11.1,14.4,0)
end()

begin('Comparisons    /    smaller examples')
heading('7   Two useful comparisons')
sub('7.1   A specialisation of an earlier six-site family')
para('Take the coordinates of Pozdnyakov and Ceriotti [10, Eq. (2) and Appendix A] with <i>p</i> = 40, <i>v</i><sub>x</sub> = 5, <i>c</i><sub>z</sub> = 5, <i>w</i><sub>z</sub> = −5 and all <i>y</i> coordinates zero. Give <i>z</i> period 13. The following transport calculation is a deduction from their geometry.')
tab([['Column','0','5','10','20','25','30'],['Height in P','5','0','5','−5','0','−5'],['Height in R','5','0','−5','−5','0','5']], [11,122,179,242,304,369,430],20)
para('Matching by column preserves the absolute displacement pairs modulo independent changes of coordinate signs. This follows by exchanging the equal horizontal separations to columns 10 and 30 from 0 or 20, and conversely. The height differences to the zero-height columns just change sign. Thus all radial lists agree. At horizontal offset 10 the signed heights 0, −10, 0, 10 permute. Opposite height differences from the changed columns to the remaining ones exchange, giving equal vector autocorrelations.')
para('Successive gaps of 5 admit lifts of height 5 or 8 in magnitude, sufficient for vertical winding. The two gaps of 10 first connect the triples at squared lengths 109 in P and 100 in R. The path with columns as above followed by 40 has heights (5, 0, 5, 8, 13, 8, 5) in P and (5, 0, −5, −5, 0, 5, 5) in R. For the respective threshold <i>m</i>, its resistance gives K ≥ 1/(4<i>q</i><super>−50</super> + 2<i>q</i><super>−m</super>). Voltages 0 and 1/2 on the triples give the matching leading constant 1/2 by the same tail estimate.')
para('Thus K<sub>R</sub>/K<sub>P</sub> ∼ exp(9β). But the triangle with squared sides 50, 50 and 100 occurs twice per cell in P and never in R. The broader phenomenon of transport contrast admits a much shorter construction than Theorem 1.')
sub('7.2   A 39-site comparison')
para('Use a cell of periods (84, 0) and (0, 14) with horizontal columns {0, 2, 6} + 12ℤ together with either {1, 3, 7} + 14ℤ or its negative. Place sites at heights <i>y</i> ≡ 4<i>x</i> mod 14. This adapts the parity idea of [4, 7]. The multiplier 13 modulo 84 matches the radial lists. At fixed root parity the even and odd tests factor by the Chinese remainder theorem since gcd(12, 14) = 2. Any one or two tests on one layer agree under reversal. The argument of Section 2 therefore gives pooled equality through five.')
para('The points (0, 0), (1, 4), (2, −6), (3, −2), (6, −4), (7, 0) have two copies versus none. The vectors of squares 13 and 17 are each unique up to sign, and their dot product fixes the relative sign. Translation checks give first columns 0 and 71 in the first set. The proofs in Joint and Example give bridge lengths 7 and √52, leading ratio (2/5) exp(3β) in first-over-second order and a ratio above 13,105 at <i>q</i> = 1/32.',11.15,14.3,8)
para('Neither 39-site pattern admits a symmetry beyond translations. An odd horizontal shift would exchange 21 even with 18 odd columns. An even shift must preserve layers of least periods 12 and 14. The full translation lattice therefore has a unique shortest axis, the vertical. Only coordinate sign changes remain. A horizontal reversal cannot preserve {0, 2, 6} mod 12. A vertical reversal would require one shift congruent to 8<i>x</i> mod 14 at both 0 and 2, which is impossible.',11.1,14.35,0)
end()


begin('Verification    /    references')
heading('8   Proof record and sources')
para('Ambiguity of two-point data has long been studied in diffraction and heterogeneous media [1, 2]. Fernández and Fritzen [3] report a 16.50% numerical difference between effective conductivity tensors of periodic composites with identical two-point correlations. Critical paths in hopping conduction have a long history [11]. Our quantitative comparison uses explicit current and voltage certificates, without a critical-path approximation.',11.25,14.5,7)
sub('8.1   Formal scope')
para('<b>Lean 4.19.</b> Seven and SevenPool establish directed counts through three and the equality of ordered squared-distance matrix counts through seven. Eight and Sharp prove rigidity, the unique labelling and the one-versus-zero octet count. Oblique proves the opposite-direction identities. ObliqueCert, Indexed, ObliqueTail and ObliquePower link the two layers to the edge geometry, energy sums, trial drops and currents. Contrast proves bounds, unboundedness, the two-billion comparison and the combined result. The symbol T in the formal definitions denotes the pattern called Q here.',11.1,14.35,7)
para('<b>Written and computational steps.</b> Conversion to unlabelled congruence classes, radial lists and diffraction, the interpretation of the variational infimum, the β substitution and the extension in Section 6 use the arguments above. The lifted walks and bridge lengths for the 144-site example use exact Python certificates. Section 7.1 uses written and Python checks. The accompanying README records the formal coverage of the 39-site example. No material measurement enters the calculation.',11.1,14.35,7)
small('OpenAI Codex assisted with the mathematics, formal proofs, computational checks and writing.',5)
sub('8.2   References')
def ref(num,body,link):
    global y
    text(X+1,y-9.1,'['+str(num)+']','UIM',8.7,teal)
    para('<a color="#204C61" href="'+link+'">'+body+'</a>',9.7,11.8,5.2,'Body',ink,24,A-24)
    transcript[-1]=str(num)+'. ['+body+']('+link+')'
ref(1,'U. Grimm and M. Baake. Homometric point sets and inverse problems. Z. Kristallogr. 223 (2008).','https://doi.org/10.1524/zkri.2008.1043')
ref(2,'Y. Jiao, F. H. Stillinger and S. Torquato. Geometrical ambiguity of pair statistics. II. Heterogeneous media. Phys. Rev. E 82, 011106 (2010).','https://doi.org/10.1103/PhysRevE.82.011106')
ref(3,'M. Fernández and F. Fritzen. On the generation of periodic discrete structures with identical two-point correlation. Proc. R. Soc. A 476, 20200568 (2020), Eq. (3.16).','https://pmc.ncbi.nlm.nih.gov/articles/PMC7655758/')
ref(4,'Counterexamples to completeness of higher-order pointwise distance distributions. Public manuscript in elazarg/fresh, commit 73fbb22, §1 (3 December 2026).','https://github.com/elazarg/fresh/blob/73fbb22f2eadf926e08cdfb51cc2103c5c1b1256/sources/tool-proposals/pilots-08/pdd-counterexamples.tex#L30-L80')
ref(5,'D. Widdowson and V. Kurlin. Higher-order, generically complete, continuous, and polynomial-time invariants of crystalline materials. Comput. Appl. Math. (2026).','https://doi.org/10.1007/s40314-026-03905-z')
ref(6,'J. McManus and V. Kurlin. Computing the bridge length. Acta Cryst. A (2025), Definition 2.','https://doi.org/10.1107/S2053273325008253')
ref(7,'M. Domina and M. Ceriotti. Using large language models to probe the limits of atom-centered structural descriptors. J. Chem. Phys. 165, 144108 (2026). Supplement S1, Eqs. (S7)–(S10) and discussion on pp. 16–17.','https://arxiv.org/pdf/2607.26984v2#page=14')
ref(8,'X. Deng and R. V. Moody. How model sets can be determined by their two-point and three-point correlations. J. Stat. Phys. 135, 621–637 (2009), §7.','https://arxiv.org/pdf/0901.4381#page=12')
ref(9,'X. Deng and R. V. Moody. Weighted model sets and their higher point-correlations. Canad. Math. Bull. 55, 487–497 (2012), §5.','https://arxiv.org/pdf/0904.4552#page=6')
ref(10,'S. N. Pozdnyakov and M. Ceriotti. Incompleteness of graph neural networks for points clouds in three dimensions. Mach. Learn. Sci. Technol. 3, 045020 (2022), Eq. (2) and Appendix A.','https://arxiv.org/pdf/2201.07136#page=3')
ref(11,'V. Ambegaokar, B. I. Halperin and J. S. Langer. Hopping conductivity in disordered systems. Phys. Rev. B 4, 2612 (1971).','https://doi.org/10.1103/PhysRevB.4.2612')
end()
pdf.save()
(HERE/'manuscript.md').write_text('\n\n'.join(transcript)+'\n',encoding='utf-8',newline='\n')
