"""Necessary inequalities for the ranks of distances in a strictly convex polygon."""
from itertools import permutations,combinations,product

def cases(n):
    k = n//2-1
    return [(a,b,n-a-b) for a in range(k,0,-1) for b in range(a,0,-1) if 1<=n-a-b<=b]

class Encoding:
    def __init__(self, lengths, k=None, options='sax'):
        self.n=n=sum(lengths)
        self.L=lengths
        self.k=k or n//2-1
        self.options=options
        self.c=[]
        self.ids={}
        self.tr=self.var(('true',))
        self.add(self.tr)
        self.pins=range(n)
        self.abc=(0,lengths[0],sum(lengths[:2]))
        self.base()
        if 's' in options: self.sectors()
        if 'a' in options: self.adjacent()
        if 'x' in options: self.longshort()
        if 'd' in options: self.disk()
        if 'q' in options: self.quads()
        if 't' in options: self.tree()
        if 'f' in options: self.fan()
        if 'm' in options: self.mirror()
        if 'g' in options:
            if tuple(lengths)!=(10,7,5) or self.k!=10:
                raise ValueError("The rank restriction g is only for 10-7-5 with k=10")
            # At B=10 the ranks of targets 11..17 strictly increase.
            # This is the union of all 111 screened choices outside the nine.
            self.add(self.r(10,17,8))
            self.add(self.r(10,17,9),self.r(10,16,6))

    def var(self,key):
        return self.ids.setdefault(key,len(self.ids)+1)

    def add(self,*lits):
        self.c.append(lits)

    def chain(self,a,b,step=1):
        return [(a+step*i)%self.n for i in range((step*(b-a))%self.n+1)]

    def caps(self):
        for a,b,c in permutations(self.abc):
            s=1 if (b-a)%self.n < (c-a)%self.n else -1
            yield a,b,c,self.chain(a,b,s),self.chain(b,c,s)

    def r(self,p,a,h):
        if h<=0: return self.tr
        if h>=self.k: return -self.tr
        return self.var(('r',p,a,h))

    def lt(self,p,a,b):
        return self.var(('l',p,a,b))

    def base(self):
        k,add,r,lt=self.k,self.add,self.r,self.lt
        for p,a in permutations(self.pins,2):
            for h in range(2,k): add(-r(p,a,h),r(p,a,h-1))
        for p,a,b in permutations(self.pins,3):
            v=lt(p,a,b)
            for h in range(k): add(-v,-r(p,a,h),r(p,b,h+1))
            for h in range(1,k): add(v,-r(p,b,h),r(p,a,h))
            add(-v,-lt(p,b,a))
            # pa < pb implies pa < ab or ab < pb
            add(-v,lt(a,p,b),lt(b,a,p))
        for a,b,c,d in combinations(self.pins,4):
            for i,j,h,l in ((a,b,c,d),(b,c,d,a),(c,d,a,b),(d,a,b,c)):
                # ih + jl > il + jh
                add(lt(i,l,h),lt(j,h,l))
                # ih + jl > ij + hl
                add(lt(i,j,h),lt(l,h,j))
        for a,b,c,ab,bc in self.caps():
            for x,y,z in combinations(ab,3): add(lt(x,y,z))

    def sect(self,p,x,i):
        return self.var(('s',p,x,i))

    def sectors(self):
        s,lt,add=self.sect,self.lt,self.add
        for p in self.pins:
            rays=self.chain((p+1)%self.n,(p-1)%self.n)
            add(-s(p,rays[0],1))
            for a in rays: add(-s(p,a,2),s(p,a,1))
            for a,b in zip(rays,rays[1:]):
                for j in (1,2): add(-s(p,a,j),s(p,b,j))
            for a,b in combinations(rays,2):
                u,v=lt(a,b,p),lt(b,a,p)
                add(u,v,s(p,b,1))
                add(u,v,-s(p,a,1),s(p,b,2))
                add(u,v,-s(p,a,2))
        for a,b,c,ab,bc in self.caps():
            if (b-a)%self.n > (c-a)%self.n: continue
            for x,y,z in combinations(ab,3):
                add(s(y,x,1))
                add(-s(y,z,1),s(y,x,2))
                add(-s(y,z,2))

    def adjacent(self):
        lt,add=self.lt,self.add
        for a,b,c,ab,bc in self.caps():
            for x in ab[1:-1]:
                # |bc|>=|ba| => |xc|>|xa|
                add(lt(b,c,a),lt(x,a,c))
                add(lt(a,x,c),lt(b,x,c))
                for z in bc[1:]:
                    # Yüksel, adjacent-cap rules 1-3
                    add(lt(a,c,b),lt(b,x,z),lt(a,x,z))
                    add(lt(b,x,c),lt(a,x,z))
                    add(lt(c,a,b),lt(x,b,a),lt(b,x,z),lt(a,x,z))
                    if 'b' in self.options:
                        add(lt(a,c,x),lt(b,x,z),lt(a,x,z))

    def longshort(self):
        s,lt,add=self.sect,self.lt,self.add
        for a,b,c,ab,bc in self.caps():
            if 's' in self.options and (b-a)%self.n < (c-a)%self.n:
                for x,y,z in combinations(ab,3):
                    add(lt(a,c,b),lt(b,c,a),-s(y,z,1))
                    add(lt(a,c,b),lt(b,c,a),s(y,x,2))
            for x in ab[1:-1]:
                for z in bc[1:]:
                    add(lt(a,c,b),lt(c,a,b),lt(x,b,z),lt(z,b,x))

    def obt(self,p,a,b): # angle apb >= pi/2
        return self.var(('obt',p,min(a,b),max(a,b)))

    def disk(self):
        add,lt,o=self.add,self.lt,self.obt
        for p in self.pins:
            rays=self.chain((p+1)%self.n,(p-1)%self.n)
            for i,j in combinations(range(len(rays)),2):
                a,b=rays[i],rays[j]
                v=o(p,a,b)
                add(-v,lt(a,p,b))
                add(-v,lt(b,p,a))
                if i: add(-v,o(p,rays[i-1],b))
                if j+1<len(rays): add(-v,o(p,a,rays[j+1]))
            for a in rays[1:-1]: add(-o(p,rays[0],a),-o(p,a,rays[-1]))
            b=(p+self.k+1)%self.n
            if b!=p: add(*[-o(a,p,b) for a in self.chain(p,b)[1:-1]])
        for a,b,c,d in combinations(self.pins,4):
            add(o(a,b,d),o(b,a,c),o(c,b,d),o(d,a,c))
        for a,b,c in combinations(self.pins,3):
            for i,j,h in ((a,b,c),(b,c,a),(c,a,b)):
                for x in self.chain(i,j)[1:-1]:
                    # h,i,x,j with hx <= hi,hj
                    add(lt(h,i,x),lt(h,j,x),o(x,i,j))
                    # distance dominance
                    add(-o(h,i,j),lt(i,h,x),lt(j,h,x),o(x,i,j))
                    add(-o(x,i,j),lt(i,x,h),lt(j,x,h),o(h,i,j))
        for a,b,c,ab,bc in self.caps():
            add(-o(c,a,b))
            for x in ab[1:-1]: add(o(x,a,b))

    def tree(self):
        lt,add=self.lt,self.add
        def cap(a,b): return self.var(('cap',a,b))
        for u,v,w,uv,vw in self.caps():
            if (v-u)%self.n > (w-u)%self.n: continue
            add(cap(u,v))
            for i,j in combinations(range(len(uv)),2):
                a,b=uv[i],uv[j]
                if j==i+1: continue
                choices=[]
                for k in range(i+1,j):
                    p=uv[k]
                    sel=self.var(('tri',a,p,b))
                    choices.append(sel)
                    add(-sel,cap(a,p)); add(-sel,cap(p,b))
                    for h,l in [(a,b),(b,a)]:
                        for z in self.pins:
                            if z in (h,p,l): continue
                            add(-sel,lt(p,h,z),lt(l,z,h))
                    for h,l,hp,pl in [(a,b,uv[i+1:k],uv[k+1:j+1]),(b,a,uv[k+1:j],uv[i:k])]:
                        for x in hp:
                            for z in pl:
                                # U=h,V=p,W=l.  hx < hl by cap order.
                                add(-sel,lt(p,x,z),lt(h,x,z))
                            for z in self.chain(b,a)[1:-1]:
                                # shorter child: x in hp, z in opposite parent arc
                                add(-sel,lt(p,l,h),lt(h,x,z),lt(p,x,z))
                                add(-sel,lt(p,l,x),lt(h,x,z),lt(p,x,z))
                add(-cap(a,b),*choices)

    def fan(self):
        add,lt=self.add,self.lt
        for p in self.pins:
            rays=self.chain((p+1)%self.n,(p-1)%self.n)
            def bit(i,j,h): return self.var(('fan',p,i,j,h))
            for i,j,h in combinations(range(len(rays)),3):
                a,b,c=rays[i],rays[j],rays[h]
                v=bit(i,j,h) # first angular gap <= second
                if i: add(-bit(i-1,j,h),v)
                if j>i+1: add(-v,bit(i,j-1,h))
                if h+1<len(rays): add(-v,bit(i,j,h+1))
                # Equal outside radii: gap test independent of middle radius
                add(lt(p,a,c),lt(p,c,a),-v,-lt(b,c,a))
                add(lt(p,a,c),lt(p,c,a),v,lt(b,c,a))
                # middle radius <= smaller outer radius
                add(lt(p,c,a),lt(p,a,b),-v,-lt(b,c,a))
                add(-lt(p,a,c),lt(p,a,b),-v,lt(b,a,c))
                add(lt(p,a,c),lt(p,c,b),v,lt(b,c,a))

    def quads(self):
        # P=(a,b,c,d), Q=(a,d,e,f). Restrict to adjacent b,c and e,f
        # to keep the number of clauses small. Q's second and third sides
        # compare via ef <= ed <= dc <= cb. One diagonal changes strictly.
        lt,add=self.lt,self.add
        for a in self.pins:
            for step in (1,-1):
                order=self.chain(a,(a-step)%self.n,step)
                for i,j,k in combinations(range(1,self.n-2),3):
                    b,c,d,e,f=(order[t] for t in (i,i+1,j+1,k+1,k+2))
                    bad=(lt(a,b,d),lt(c,b,d),lt(d,c,e),lt(e,d,f),lt(a,d,f))
                    add(*bad,lt(a,e,c),-lt(d,b,f))
                    add(*bad,-lt(a,c,e),lt(d,f,b))

    def mirror(self):
        # With reflection symmetry the support can be chosen so that two
        # of its contacts are a reflected pair. The third may be fixed.
        n=self.n
        choose=[]
        for a,b in combinations(self.abc,2):
            g=self.var(('mirror',a,b))
            choose.append(g)
            def ref(j): return (a+b-j)%n
            def side(j): return (2*j-a-b)%(2*n)
            for p,x in permutations(self.pins,2):
                for h in range(1,self.k):
                    self.add(-g,-self.r(p,x,h),self.r(ref(p),ref(x),h))
                if 0<side(p)<n and 0<side(x)<n:
                    self.add(-g,self.lt(p,x,ref(x)))
            for p in self.pins:
                if ref(p)==p:
                    for x in self.pins:
                        if x!=ref(x): self.add(-g,-self.lt(p,x,ref(x)))
        self.add(*choose)

    def rows(self,model):
        ys={v for v in model if v>0}
        return [[-1 if a==p else sum(self.r(p,a,h) in ys for h in range(1,self.k)) for a in self.pins] for p in self.pins]
