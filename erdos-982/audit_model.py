"""Derive a second set of admissible SAT clauses directly from the geometric rules.
No calls to the encoder's clause constructors. The symbol table is the interface.
Clauses that are true constants, duplicates or permutations carry no information.
"""
from itertools import combinations as choose, permutations as perm
from collections import Counter

def check_model(symbols, formula, sizes, opts='saxbtd', k=10, orientation='plain'):
    n=sum(sizes)
    assert opts in ('sax','saxbtd','saxbtdg')
    assert set(symbols.values())==set(range(1,len(symbols)+1))
    assert len(symbols.values())==len(set(symbols.values()))
    true=symbols[('true',)]
    assert (true,) in formula
    allowed=set()
    def clean(row):
        if true in row: return None
        s=set(row)
        s.discard(-true)
        if any(-x in s for x in s):return None
        return tuple(sorted(s))
    def allow(*row):
        cl=clean(row)
        if cl is not None: allowed.add(cl)
    pins=list(range(n))
    contacts=[0,sizes[0],n-sizes[2]]
    def arc(p,q):
        return [(p+i)%n for i in range((q-p)%n+1)]
    chains=[arc(p,q) for p,q in zip(contacts,contacts[1:]+contacts[:1])]
    def R(p,x,j):
        assert p!=x
        return symbols['r',p,x,j] if 0<j<k else (true if j<=0 else -true)
    def L(p,x,y):
        assert len({p,x,y})==3
        return symbols['l',p,x,y]
    def S(p,x,j):
        return symbols['s',p,x,j]
    def D(p,x,y):
        assert len({p,x,y})==3
        return symbols['obt',p,min(x,y),max(x,y)]
    # Each row is a total preorder witnessed by a monotone threshold sequence.
    for p in pins:
        fan=pins[p+1:]+pins[:p]
        allow(-S(p,fan[0],1))
        for x in fan:
            for j in range(1,k-1):allow(R(p,x,j),-R(p,x,j+1))
            allow(S(p,x,1),-S(p,x,2))
        for i in range(1,n-1):
            for j in [1,2]:allow(S(p,fan[i],j),-S(p,fan[i-1],j))
        for x,y in choose(fan,2):
            allow(-L(p,x,y),-L(p,y,x))
            for a,b in [(x,y),(y,x)]:
                # A true comparison separates the thresholds by one.
                for j in range(1,k+1):allow(-R(p,a,j-1),R(p,b,j),-L(p,a,b))
                for j in range(1,k):allow(-R(p,b,j),R(p,a,j),L(p,a,b))
                # The remaining triangle side cannot lie in a reversed interval.
                allow(-L(p,a,b),L(b,a,p),L(a,p,b))
            # Apex angle >=60 forces distinct sector indices.
            cond=[L(x,y,p),L(y,x,p)]
            allow(*cond,S(p,y,1))
            allow(*cond,S(p,y,2),-S(p,x,1))
            allow(*cond,-S(p,x,2))
    # Quadrilateral comparisons. For each pair of opposite sides, allow
    # either matching of diagonals to sides at their shared vertices.
    def LT(e,h):
        p,=set(e)&set(h)
        x,=set(e)-{p}
        y,=set(h)-{p}
        return L(p,x,y)
    for a,b,c,d in choose(pins,4):
        for e,h in [((a,b),(c,d)),((b,c),(d,a))]:
            allow(LT(e,(a,c)),LT(h,(b,d)))
            allow(LT(e,(b,d)),LT(h,(a,c)))
        if 'd' not in opts: continue
        allow(D(a,b,d),D(b,a,c),D(c,b,d),D(d,a,c))
        for x,y,u,v in [(a,c,b,d),(b,d,a,c)]:
            for p,q in [(u,v),(v,u)]:
                # If pq is no greater than p's sides, angle xqy is obtuse.
                allow(L(p,x,q),L(p,y,q),D(q,x,y))
                # A shorter pair of endpoint distances stays in the disk.
                allow(-D(p,x,y),D(q,x,y),L(x,p,q),L(y,p,q))
    if 'd' in opts:
        for p in pins:
            fan=arc((p+1)%n,(p-1)%n)
            for j,y in enumerate(fan):
                for i in range(j):
                    x=fan[i]
                    out=-D(p,x,y)
                    allow(out,L(x,p,y))
                    allow(out,L(y,p,x))
                    if i>0:allow(out,D(p,fan[i-1],y))
                    if j<len(fan)-1:allow(out,D(p,x,fan[j+1]))
                if 0<j<len(fan)-1:allow(-D(p,y,fan[-1]),-D(p,y,fan[0]))
            allow(*(-D(x,p,fan[k]) for x in fan[:k]))
    for chain in chains:
        for x,y,z in choose(chain,3):
            allow(L(x,y,z));allow(L(z,y,x))
            allow(-S(y,z,2));allow(S(y,x,1));allow(-S(y,z,1),S(y,x,2))
            a,b=chain[0],chain[-1]
            c,=set(contacts)-{a,b}
            short=[L(a,c,b),L(b,c,a)]
            allow(*short,S(y,x,2));allow(*short,-S(y,z,1))
        a,b=chain[0],chain[-1]
        c,=set(contacts)-{a,b}
        if 'd' in opts:
            allow(-D(c,a,b))
            for x in chain[1:-1]:allow(D(x,a,b))
    # Fix a joint contact. The two chains emanating from it can play either role.
    for index,b in enumerate(contacts):
        left=chains[(index-1)%3][::-1]
        right=chains[index]
        for U,V in [(left,right),(right,left)]:
            a,c=U[-1],V[-1]
            for x in U[1:-1]:
                allow(L(x,a,c),L(b,c,a))
                allow(L(b,x,c),L(a,x,c))
                for y in V[1:]:
                    concl=L(a,x,y)
                    allow(concl,L(b,x,c))
                    allow(concl,L(b,x,y),L(a,c,b))
                    allow(concl,L(b,x,y),L(x,b,a),L(c,a,b))
                    if 'b' in opts:allow(concl,L(b,x,y),L(a,c,x))
                    allow(L(y,b,x),L(x,b,y),L(a,c,b),L(c,a,b))
    if 't' in opts:
        for ch in chains:
            def active(u,v): return symbols['cap',u,v]
            allow(active(ch[0],ch[-1]))
            for u,v in choose(ch,2):
                inner=arc(u,v)[1:-1]
                if not inner: continue
                allow(-active(u,v),*(symbols['tri',u,j,v] for j in inner))
                for j in inner:
                    off=-symbols['tri',u,j,v]
                    allow(off,active(u,j));allow(off,active(j,v))
                    for end,other,sub,sib in [
                        (u,v,arc(u,j)[1:-1],arc(j,v)[1:]),
                        (v,u,arc(j,v)[1:-1],arc(u,j)[:-1])]:
                        for point in set(pins)-{u,v,j}:
                            allow(off,L(other,point,end),L(j,end,point))
                        for x in sub:
                            for y in sib:
                                allow(off,L(end,x,y),L(j,x,y))
                            for y in set(pins)-set(arc(u,v)):
                                for role in [x,end]:
                                    allow(off,L(j,other,role),L(j,x,y),L(end,x,y))
    if 'g' in opts:
        assert tuple(sizes)==(10,7,5)
        allow(R(10,17,8))
        allow(R(10,16,6),R(10,17,9))
    if orientation != 'plain':
        assert tuple(sizes)==(10,6,6) and orientation in ('oriented','tiebreak')
        # The larger of the two local ranks labels B. A tie at 5 may be
        # broken by choosing the larger Euclidean distance at B.
        for h in range(1,k): allow(R(10,16,h),-R(0,16,h))
        if orientation=='tiebreak': allow(-L(16,10,0),R(10,16,6))
    seen=set(clean(row) for row in formula)
    seen.discard(None)
    if seen-allowed or allowed-seen:
        inv={v:j for j,v in symbols.items()}
        def show(c): return [(1 if i>0 else -1,inv[abs(i)]) for i in c]
        raise ValueError((len(seen-allowed),len(allowed-seen),[show(c) for c in list(seen^allowed)[:3]]))
    return len(seen)
