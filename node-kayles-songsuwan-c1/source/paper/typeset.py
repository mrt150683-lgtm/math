"""Preprint. Run with Python 3 and ReportLab 4, Cambria and Calibri fonts."""
from pathlib import Path
from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.styles import ParagraphStyle
from reportlab.platypus import Paragraph
from reportlab.pdfbase import pdfmetrics as pm
from reportlab.pdfbase.ttfonts import TTFont
import os
base=Path(__file__).resolve().parent
fonts=Path(os.environ.get('NK_FONTS','C:/Windows/Fonts'))
for name,file in [('R','cambria.ttc'),('I','cambriai.ttf'),('B','cambriab.ttf'),('BI','cambriaz.ttf'),('S','calibri.ttf'),('SB','calibrib.ttf'),('M','consola.ttf')]:
    pm.registerFont(TTFont(name,str(fonts/file)))
pm.registerFontFamily('R',normal='R',bold='B',italic='I',boldItalic='BI')
pm.registerFontFamily('S',normal='S',bold='SB',italic='S',boldItalic='SB')
W,H=A4
L=53
R=W-L
width=R-L
pdf=Canvas(str(base/'Songsuwan-Conjecture-1.pdf'),pagesize=A4, invariant=1)
pdf.setTitle("A period-four counterexample to Songsuwan's first Node-Kayles conjecture")
pdf.setAuthor('@quantum_states')
C=HexColor
ink='#152537'
teal='#006C6D'
grey='#495D70'
line='#C9D8DC'
tint='#ECF5F3'
rust='#A33F1C'
def text(x,y,s,face='R',size=11,color=ink,align='left'):
    pdf.setFont(face,size);pdf.setFillColor(C(color))
    for ch in s:
        if ord(ch)>127 and not pm.getFont(face).face.charToGlyph.get(ord(ch)): raise ValueError((face,ch))
    if align=='left': assert x+pm.stringWidth(s,face,size)<R+2,(x,s)
    {'left':pdf.drawString,'center':pdf.drawCentredString,'right':pdf.drawRightString}[align](x,H-y,s)
def rule(x,y,X,Y,color=line,t=0.65):
    pdf.setStrokeColor(C(color));pdf.setLineWidth(t);pdf.line(x,H-y,X,H-Y)
def rect(x,y,w,h,fill=tint):
    pdf.setFillColor(C(fill));pdf.rect(x,H-y-h,w,h,stroke=0,fill=1)
def body(s,size=11.65,lead=15.8,space=9,face='R',color=ink):
    global y
    p=Paragraph(s,ParagraphStyle('Normal',fontName=face,fontSize=size,leading=lead,textColor=C(color),
        splitLongWords=0,allowWidows=1,allowOrphans=1))
    h=p.wrap(width,1000)[1]
    p.drawOn(pdf,L,H-y-h)
    y+=h+space
def eq(s,sz=13):
    global y
    assert pm.stringWidth(s,'R',sz)<width,s
    text(W/2,y+13,s,'R',sz,teal,'center')
    y+=26
def head(s):
    global y
    y+=4
    text(L,y+12,s,'SB',14.2,teal)
    y+=22
def table(cols,rows,sz=10.8,step=20):
    global y
    for i,row in enumerate(rows):
        if i==0:rect(L,y,width,step,tint)
        for j,cell in enumerate(row):
            f='SB' if i==0 else 'R'
            w=pm.stringWidth(cell,f,sz)
            assert w+8<((cols[j+1] if j+1<len(cols) else width)-cols[j]),(cell,w)
            text(L+cols[j]+5,y+step*.68,cell,f,sz,teal if i==0 else ink)
        y+=step
        rule(L,y,R,y)
    y+=11
def begin(i,s):
    global y
    text(L,36,'COMBINATORIAL GAME THEORY     /     NODE-KAYLES','SB',9.1,teal)
    text(R,36,'PREPRINT     /     14 DEC 2026','S',9.1,grey,'right')
    rule(L,45,R,45)
    text(L,811,'@quantum_states     /     Research note  ·  Version 1.3','S',9.4,grey)
    text(R,811,str(i)+'    /    7','SB',9.4,teal,'right')
    rule(L,793,R,793)
    if s:
        text(L,84,s,'B',22)
        y=102
    else:y=65
def finish():
    print('Page ends at',round(y), 'of 787')
    assert y <= 787, 'The text exceeds the page area'
    pdf.showPage()
def vertex(x,yt,rad=3.4,col=ink):
    pdf.setFillColor(C(col));pdf.circle(x,H-yt,rad,fill=1,stroke=0)
def figure():
    global y
    t=y+63
    x=L+175
    rule(L+14,t,L+73,t,grey,1.3);rule(L+102,t,x,t,grey,1.3)
    for dx in [14,42,70,104,132]:vertex(L+dx,t)
    for dx in [81,87,93]:vertex(L+dx,t,1.05,grey)
    text(L+14,t-15,'root','S',10.2,grey,'center')
    text(L+93,t+22,'110 edges','SB',10.5,teal,'center')
    for dy in [-44,0,44]:
        r=t+dy
        rule(x,t,x+55,r,grey,1.05)
        rule(x+55,r,x+184,r,grey,1.05)
        for v in (-12,12):
            rule(x+184,r,x+218,r+v,grey,1.05)
            vertex(x+218,r+v,3.5,teal)
        for j in range(4):
            vertex(x+55+43*j,r,3.55,teal)
    vertex(x,t,5.2,rust)
    text(x-2,t-16,'hub','SB',10.5,rust,'center')
    text(R-1,t-3,'3 forks','SB',10.6,teal,'right')
    text(R-1,t+10,'shown','S',10.5,grey,'right')
    y+=130
    body('<b>Figure 1.</b> A path ends at the hub. Each of the n branches adds four vertices in a line and two leaves at the far end. Dots abbreviate the path. The tree has 111 + 6n vertices.',10.1,13,8,'S',grey)

begin(1,None)
text(L,85,"A period-four counterexample to",'B',24)
text(L,114,"Songsuwan’s first Node-Kayles conjecture",'B',24)
y=132
body('<b>Abstract.</b> We refute Songsuwan’s Conjecture 1 [1, §4]. Varying one branching number in a level-regular tree can give Grundy values of least eventual period four. We determine two complete sequences. Lean verifies the conclusions for the recurrence of §§1–2. We derive that recurrence from the graph in the text.',11.7,15.7,8)
body('A move in Node-Kayles deletes a vertex and its neighbours. The player without a move loses. The conjecture predicts eventual equality at a shift of two.',11.5,15,7)
body('In T(a₁, …, a<sub>d</sub>), each vertex at depth i − 1 has a<sub>i</sub> children for 1 ≤ i ≤ d. Write 1<super>h</super> for h consecutive ones. Fix the tree family X<sub>h</sub>(n) = T(1<super>h</super>, n, 1, 1, 1, 2). Only the number n of forks varies.')
figure()
head('Theorem 1.  Exact values at handle length 110')
body('For positive n, write G for the Grundy value. The table gives G(X<sub>110</sub>(n)). Lean proves the same formula for F(0,0,0,n; 110) in the recurrence of §§1–2.')
table([0,354],[('Branch count n','Grundy value'),('Odd','4'),('n ≡ 2 (mod 4) and n ≥ 14','3'),('All remaining positive even n','7')],11.6,22)
body('Hence for every integer k ≥ 3,')
eq('G(X₁₁₀(4k)) = 7                  and                  G(X₁₁₀(4k + 2)) = 3.',14)
body('Shift four works from n = 11 but fails at n = 10. Odd shifts exchange an odd index with an even one. Thus the least eventual period is exactly four.')
head('Why the distinction matters')
body('Every entry is positive, so the first player wins each of these trees in isolation. The periodicity question concerns the complete Grundy value. Adding a disjoint copy of X<sub>110</sub>(12), worth 7, makes the difference visible as a change of winner, since 7 ⊕ 7 = 0 and 3 ⊕ 7 = 4.')
finish()

begin(2,'1   From the tree to its options')
body('Write mex for the least nonnegative integer missing from a set. The value of a position is the mex of its option values. By the Sprague-Grundy theorem, disjoint components combine by bitwise exclusive or, denoted by ⊕. Repeated option values have no effect.')
body('Let F(a,b,c,d; h) be the value at a hub with a, b, c ordinary arms of lengths one, two and three respectively, d forks, and a handle of length h. Lengths count edges from the hub. The required value is F(0,0,0,n; h). All counts may be zero.')
head('Detached components')
body('Write p(k) for the value of a path on k vertices and set p(k) = 0 for k ≤ 0. Playing its ith vertex leaves at most two paths. For k ≥ 1 this gives')
eq('p(k) = mex { p(i − 2) ⊕ p(k − i − 1)  |  1 ≤ i ≤ k }.')
body('We specialise Schubr’s repeated-branch recurrence [5, §2.1], treating the handle as a distinguished arm when h &gt; 0. The first vertex of each branch is adjacent to the hub. Deleting it alone differs from playing it.')
table([0,133,228,358],[('Branch','Intact','First deleted','First selected'),('One vertex','1','0','0'),('Two vertices','1','1','0'),('Three vertices','2','1','1'),('Fork','0','3','1')],11,19)
body('For the detached fork, moves along its four stem vertices and then at a leaf give 1, 2, 1, 1, 3. With the first stem vertex absent, the corresponding options are 2, 0, 1, 0. Their mex values are 0 and 3. The leaves are interchangeable. The same fork data appear in [5, Table 2.1].')
head('Moves that remove the hub')
body('Put [x] = x mod 2, B = [b] ⊕ [c] ⊕ 3[d] and D = [a] ⊕ [b] ⊕ 2[c]. Products are ordinary multiplication. Select a first vertex only when its arm is present.')
table([0,308],[('Selected vertex','Option value'),('Hub','B ⊕ p(h − 1)'),('First on an arm of length 1 or 2, or a fork','D ⊕ 1 ⊕ p(h)'),('First on an arm of length 3','D ⊕ 3 ⊕ p(h)'),('First on the handle, if h > 0','D ⊕ p(h − 2)')],11,19.5)
body('For example, playing the first vertex of a three-vertex arm removes the hub. In D the intact arm contributes 2. Replace it by a single isolated vertex worth 1, changing D by 2 ⊕ 1 = 3. The entire handle detaches.')
finish()
begin(3,'2   Reducing the infinite recurrence')
head('Moves that retain the hub')
body('For an internal branch move, subtract one from the relevant branch count. Each pair below specifies the arm to put back and the value of the detached remainder. Read the entries in order from the second vertex outwards. Length 0 means no replacement.')
table([0,168],[('Branch','(Replacement length, detached value)'),('One vertex','No internal move'),('Two vertices','(0, 0)'),('Three vertices','(0, 0),  (1, 0)'),('Fork','(0, 2),  (1, 0),  (2, 0),  (3, 1)')],11.25,20)
body('For each pair, take F at the new counts and the same h, then apply XOR with the detached value. Playing the second vertex of a fork removes the first three stem vertices. Its last vertex and both leaves detach as a three-vertex path worth 2. Playing the third fork vertex isolates both leaves, whose values cancel. Playing one leaf instead isolates its sibling and leaves three vertices attached to the hub.')
body('Playing handle vertex r + 2, counted from the hub, leaves the shorter handle r and a detached path. These options are')
eq('F(a,b,c,d; r) ⊕ p(h − 3 − r),             0 ≤ r ≤ h − 2.')
body('Together with page 2, this lists every option. Taking their mex defines F recursively. Each recursive call decreases a + 2b + 3c + 6d + h.')
head('Lemma 1.  Values below 16 can be recovered exactly')
body('Set τ(x) = min(16, x). The path recursion gives max p(k) = 9 for 0 ≤ k ≤ 119. Every value combined with a recursive call is therefore below 16. XOR with such a value changes only the lowest four bits. It maps every integer at least 16 to another integer at least 16.')
body('To determine τ(mex), it suffices to know which integers from 0 through 15 occur. Thus a recursive value at least 16 may always be replaced by the single symbol 16. In particular, a stored 16 asserts a lower bound. No exact equality above the cutoff is used.')
head('Why the cutoff matters')
body('An unrestricted calculation gives F(0,12,2,7; 98) = 17 and F(0,10,2,7; 98) = 19. Both states have the same representative on the next page. A claim that the representation preserves every exact value would be false. Both values give the same τ, as required. The auxiliary computation is included only to illustrate why truncation is useful.')
finish()

begin(4,'3   Why the finite check suffices')
body('Put u = min(b,d) and v = b − d. Then b = u + max(v,0) and d = u + max(−v,0). For x ≥ 0 let q(t,p,x) equal x below t, and t + ((x − t) mod p) otherwise. Define R by applying q separately to the coordinates below. Keep the sign of v and leave h unchanged.')
table([0,117,210,296,399],[('Coordinate','Threshold t','Period p','Stored','Checked'),('a','1','2','0 to 2','0 to 3'),('c','7','2','0 to 8','0 to 9'),('u','14','8','0 to 21','0 to 22'),('v if v ≥ 0','3','2','0 to 4','0 to 6'),('−v if v < 0','24','12','1 to 35','1 to 37')],10.9,19)
body('Together the signed ranges give 40 stored choices. Let M be a candidate table on the 3 × 9 × 22 × 40 stored rows and 120 handle lengths. For a state s put V(s) = M(R(s)). We chose the thresholds by experiment. The wider checked ranges let us test their validity even at the boundary of each periodic range.')
body('This choice of coordinates follows the capped minimum and signed gap method of Correia [2, §3.3] and the related reductions of Schubr [3–6]. The cutoffs and periods in the table specify the reduction for this family.',11.25,15,8)
head('Lemma 2.  Every local equation occurs in the checked ranges')
body('Define P like R, increasing each of the first three thresholds by one and each signed threshold by two. This gives the checked ranges. P preserves parities, the presence of each branch type, and the four regions v ≤ −2, v = −1, v = 0 and v ≥ 1.')
body('For an integer e with |e| ≤ k and x + e ≥ 0,')
eq('q(t, p, q(t + k, p, x) + e) = q(t, p, x + e).',14)
body('Indeed, if the inner reduction changes x, both shifted arguments are at least t and remain congruent modulo p. On either signed tail apply this to the magnitude. A change of sign can only happen near zero, where P leaves v unchanged.')
table([0,114,191],[('Change (b,d)','Change v','Change u'),('(−1, 0)','−1','−1 if v ≤ 0, otherwise 0'),('(0, −1)','+1','−1 if v ≥ 0, otherwise 0'),('(+1, −1)','+2','+1 if v ≤ −2,  0 if v = −1,  −1 if v ≥ 0')],10.8,20)
body('These are all nonzero changes of (b,d) in recursive calls. The increments at s and P(s) agree, and a and c each change by at most one. The identity above now proves R(P(s)) = R(s) and equality of R on corresponding successors. Hub-removing moves agree by parity and presence. This proves the lemma.')
finish()

begin(5,'4   Verification and conclusion')
body('Construct M on representatives in increasing lexicographic order of (d,c,b,a,h). The program rejects a read from any unfilled entry. The proof only requires the following independent check of the completed table. For every state in the checked ranges use V for recursive calls, compute the options on pages 2 and 3, and check that every integer below V occurs and that V itself is absent when V &lt; 16. All entries are between 0 and 16.')
eq('4 × 10 × 23 × 44 × 120 = 4,857,600   local identities')
body('All checks pass. By Lemma 2 the identities hold for all counts. By induction on the number of non-hub vertices, Lemma 1 makes these identities precisely V = τ(F). Each recursive call has smaller weight. This argument does not assume periodicity or require the reduced table to be acyclic.')
head('Extracting the sequence')
body('At a = b = c = 0 and d = n the only varying coordinate is v = −n. Starting at n = 24 the representative is 24 + ((n − 24) mod 12), preserving the residue modulo four. The entries for n = 1 through 35 at h = 110 give the following two blocks.')
table([0,150,300],[('Range','Odd positions','Even positions'),('1 through 10','4','7'),('11 through 35','4','7 at 0 mod 4, 3 at 2 mod 4')],10.9,19)
body('All entries are exact. This proves Theorem 1. The final 2 can be replaced by any positive even number by the leaf-pair rule [1, Lemma 2.1 and Corollary 2.1].')
body('For 0 ≤ h ≤ 119 the only failures of eventual period two are 110 and 119. At h = 119, for n ≥ 12, even indices give 1. Odd indices give 10 at 3 modulo 4 and at least 16 at 1 modulo 4. The addendum recovers the exact value 17 in the latter case. For every other h in this range, the shift by two works from n = 12. This minimality statement fixes the fork shape. For each handle these claims use the entries from 12 through 35 and the same reduction modulo 12.')
head('Relation to the other conjectures')
body('The variable n occupies coordinate h + 1 in a tree of depth h + 5. For h = 110 this is coordinate 111 of 115. The fixed part is a path on h + 1 vertices. At its endpoint we attach n copies of H = T(1,1,1,2), each by an edge to its root. Thus the same examples also refute Conjecture 2 on a tree host. Correia [2] had already refuted Conjecture 2 on a cyclic host, and Schubr [3] on a tree.',11.3,15,7)
body('The point for Conjecture 1 is that rooting the path at the opposite endpoint makes the entire tree level-regular. At h = 0 we recover Schubr’s depth-five case [4, Theorem 8.1], with value 0 for odd n and 3 for even n. Our finite comparison of handle lengths makes no claim about periodicity in h under Conjecture 3.',11.3,15,7)
body('We know of no earlier counterexample to Conjecture 1. We claim no priority for the certificate method or for the failure of Conjecture 2.',10.8,14.4,4)
finish()
begin(6,'Addendum   A second exact sequence')
body('We can extract a second exact sequence from the same table. Theorem 1 stands on its own. Write A(n) = F(0,0,0,n; 119) for the value at handle length 119.')
head('Proposition 2.  Exact values at handle length 119')
body('For n = 1 through 11 the sequence of A(n) is')
eq('2,  1,  9,  1,  17,  1,  17,  1,  10,  1,  17.')
body('From n = 12 the repeating block is <b>1, 17, 1, 10</b>. The least eventual period is four, and the earliest onset is twelve.')
head('Recovering a value above the cutoff')
body('A table entry of 16 guarantees that every integer from 0 to 15 occurs as an option value. Call an option high if it is worth at least 16. Since every detached contribution is below 16, the table identifies every high option even though it may hide its exact value.')
body('Among the indices 1 to 38, the entry for A(n) is 16 exactly at')
eq('5,  7,  11,  13,  17,  21,  25,  29,  33,  37.')
body('At each such index a check of the move list gives the following two rows. Equivalent moves in different copies of a fork count as one type.')
table([0,202,298],[('State','Table entry','High option types'),('A(n) = F(0,0,0,n; 119)','16','Third stem vertex only'),('B(n) = F(1,0,0,n − 1; 119)','16','None')],11,21)
body('The move at the third vertex in A(n) leaves B(n) and two isolated vertices, whose values cancel. No option in B(n) is high, so its mex is exactly 16. Thus the only high option value in A(n) is 16. Its mex is exactly 17. Every remaining entry for A(n) is already exact.')
head('Extending the check to all positive n')
body('For n ≥ 27, each queried state has d ≥ b, b ≤ 1 and d − b = n − j for some j between 0 and 3. The largest j arises from playing the fourth stem vertex at B(n). Hence u = b, and the only varying magnitude in R is 24 + ((n − j − 24) mod 12). Shifting by 12 preserves all lookups and move types. The twelve indices 27 through 38 cover all residues.')
body('In the tail, 17 occurs precisely at 1 modulo 4. Every eventual period is therefore a multiple of four. For each positive multiple k of four, A(11 + k) = 10 while A(11) = 17. This proves both minimality statements.')
body('The package includes the post-check in verify119.js and the Lean proofs in High.lean and Exact119.lean.',10,13,0,'S',teal)
finish()
begin(7,'Verification and references')
head('What Lean checks')
body('The Lean 4.19.0 development starts with the specialised recurrence Fork.grundy in Core.lean. It proves the formula for every positive n and characterises every positive period k and starting index N. At h = 110 a shift by k works for all n ≥ N exactly when 4 divides k and N ≥ 11. At h = 119 the corresponding threshold is 12.')
body('Paths.lean proves the path recurrence at every length. In Components.lean, opts_eq_local proves that rebuilding the options from the four branch graphs gives the list in Core.lean for every choice of counts, handle length and continuation. These results and the deduction from a passing table to all counts use only standard Lean axioms.')
body('The large sweep and finite row checks in Verify, Result and Exact119 use native_decide. This adds trust in the Lean compiler and runtime through Lean.ofReduceBool. The accelerated build also uses the C compiler invoked by leanc. The graph interpretation of the recurrence, the disjoint-sum argument and the leaf-pair corollary are written proofs.')
head('How to check the graph interpretation')
body('The generic tree solver in graphs/witness.cjs builds each full graph from its branching numbers. It uses neither the proposed count reduction nor the supplied table. For n from 10 through 16 it gives the following values.')
table([0,162,207,252,297,342,387,432],[('Handle / branch count','10','11','12','13','14','15','16'),('110 edges','7','4','7','4','3','4','7'),('119 edges','1','17','1','17','1','10','1')],10.8,18)
body('The tests replay 2,709 first moves by direct deletion and compare values and option sets on 1,454 small positions. Sections 1 and 2 (pages 2 and 3) derive the recurrence for every graph in the family. Lemma 2 extends the checked equations to all branch counts for 0 ≤ h ≤ 119. The induction on page 5 then identifies the table values with τ(F).',10.95,14.4,7)
head('References')
refs=[
('N. Songsuwan. Grundy Values of Node-Kayles on Level-Regular Trees.','arXiv:2512.24221v2, Definition 1, Lemma 2.1, Corollary 2.1 and §4.','https://arxiv.org/pdf/2512.24221v2'),
('T. Correia. A fixed host and repeated five-vertex branches refute period two in Node-Kayles.','§3.3. DOI 10.5281/zenodo.24844179.','https://doi.org/10.5281/zenodo.24844179'),
('S. Schubr. A tree counterexample to Songsuwan’s Conjecture 2 on Node-Kayles.','Theorems 1.1 and 1.2. DOI 10.5281/zenodo.25135474.','https://doi.org/10.5281/zenodo.25135474'),
('S. Schubr. Exact Node-Kayles values for trees with repeated fork branches.','Theorem 8.1. DOI 10.5281/zenodo.25137898.','https://doi.org/10.5281/zenodo.25137898'),
('S. Schubr. Exact Node-Kayles values for spiders and repeated branches: arms of length at most eight,','forks and small hosts. §§2.1–2.2 and Table 2.1. DOI 10.5281/zenodo.25136840.','https://doi.org/10.5281/zenodo.25136840'),
('S. Schubr. Signed fanout reductions for repeated Node-Kayles path attachments.','§§2 and 3. DOI 10.5281/zenodo.24767371.','https://doi.org/10.5281/zenodo.24767371')]
for i,(s,t,link) in enumerate(refs,1):
    text(L,y+10,'['+str(i)+']','SB',9.8,teal)
    text(L+18,y+10,s,'S',9.8,ink)
    text(L+18,y+21,t,'S',9.6,teal)
    pdf.linkURL(link,(L,H-y-24,R,H-y+1),relative=0)
    y+=26
y+=5
body('OpenAI Codex assisted with the search, proofs, software and drafting. Claude reviewed two earlier drafts.',9.7,12,0,'S',grey)
finish()
pdf.save()
